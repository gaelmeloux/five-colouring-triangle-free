"""Independent counterexample search for the one-sided claims (no project code reused).

With the other slice B fixed, an optimal pair restricts to an optimum of the single-slice
problem on G - B: maximize |A| over induced bipartite A, then minimize e(A).  Every argument
behind the one-sided lemmas modifies A only, so single-slice optima on arbitrary
triangle-free graphs are a strictly more permissive test bed.

Claims tested on every optimum and every orbit of tight rotations:
  T0  rotation A+h-w (h tight, w on its cycle) is again optimal
  T1  a tight hole's component in G[A+h] is an induced odd cycle of length >= 5
  T2  one-sided packing: two exposed cycles anywhere in one orbit are equal, or disjoint
      with at most one edge between them
  T3  initial puncture: for any two states S0,S' of an orbit and any cycle C tight at S',
      some m in C is a hole of S0 and C-m is a whole component of G[S0]
  T4  two distinct holes tight at the same state share no neighbour
"""
import random
import subprocess
import sys
import json
from itertools import combinations


def parse_g6(line):
    data = [c - 63 for c in line.strip().encode()]
    n = data[0]
    bits = []
    for d in data[1:]:
        bits.extend((d >> k) & 1 for k in range(5, -1, -1))
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def popcount(x):
    return bin(x).count("1")


def is_bip(S, adj):
    colour = {}
    rest = S
    while rest:
        v = (rest & -rest).bit_length() - 1
        colour[v] = 0
        stack = [v]
        rest &= ~(1 << v)
        while stack:
            u = stack.pop()
            nb = adj[u] & S
            while nb:
                w = (nb & -nb).bit_length() - 1
                nb &= nb - 1
                if w in colour:
                    if colour[w] == colour[u]:
                        return False
                else:
                    colour[w] = 1 - colour[u]
                    rest &= ~(1 << w)
                    stack.append(w)
    return True


def edges(S, adj):
    t = 0
    x = S
    while x:
        v = (x & -x).bit_length() - 1
        x &= x - 1
        t += popcount(adj[v] & S)
    return t // 2


def component(S, v, adj):
    comp = 1 << v
    frontier = comp
    while frontier:
        new = 0
        x = frontier
        while x:
            u = (x & -x).bit_length() - 1
            x &= x - 1
            new |= adj[u] & S
        new &= ~comp
        comp |= new
        frontier = new
    return comp


def bits_of(x):
    out = []
    while x:
        v = (x & -x).bit_length() - 1
        x &= x - 1
        out.append(v)
    return out


def optima(n, adj):
    full = (1 << n) - 1
    for t in range(n + 1):
        cost, opts = None, []
        for H in combinations(range(n), t):
            S = full
            for v in H:
                S &= ~(1 << v)
            if not is_bip(S, adj):
                continue
            e = edges(S, adj)
            if cost is None or e < cost:
                cost, opts = e, [S]
            elif e == cost:
                opts.append(S)
        if opts:
            return n - t, cost, opts


def check_graph(n, adj, stats, fail):
    M, m, opts = optima(n, adj)
    if M == n:
        return
    stats["nonbipartite"] += 1
    optset = set(opts)
    parent = {S: S for S in opts}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    full = (1 << n) - 1
    tights = {}
    for S in opts:
        holes = full & ~S
        tl = []
        for h in bits_of(holes):
            if popcount(adj[h] & S) != 2:
                continue
            C = component(S | (1 << h), h, adj)
            verts = bits_of(C)
            stats["tight"] += 1
            # T1
            reg = all(popcount(adj[v] & C) == 2 for v in verts)
            if not (reg and len(verts) % 2 == 1 and len(verts) >= 5):
                fail.append(("T1", n, adj, S, h, C))
                continue
            tl.append((h, C))
            # T0
            for w in verts:
                S2 = (S | (1 << h)) & ~(1 << w)
                stats["rotations"] += 1
                if S2 not in optset:
                    fail.append(("T0", n, adj, S, h, w))
                else:
                    a, b = find(S), find(S2)
                    if a != b:
                        parent[a] = b
        # T4
        for (h1, C1), (h2, C2) in combinations(tl, 2):
            stats["T4pairs"] += 1
            if adj[h1] & adj[h2] & S:
                fail.append(("T4", n, adj, S, h1, h2))
        tights[S] = tl
    orbits = {}
    for S in opts:
        orbits.setdefault(find(S), []).append(S)
    for orb in orbits.values():
        cycles = {}
        for S in orb:
            for h, C in tights[S]:
                cycles.setdefault(C, set()).add(h)
        stats["orbits"] += 1
        cl = list(cycles)
        # T2 (also catches two distinct closers of one path inside the orbit)
        for C in cl:
            stats["T2pairs"] += 1
        for C1, C2 in combinations(cl, 2):
            stats["T2pairs"] += 1
            if C1 & C2:
                fail.append(("T2-meet", n, adj, C1, C2))
                continue
            cross = sum(popcount(adj[v] & C2) for v in bits_of(C1))
            if cross > 1:
                fail.append(("T2-edges", n, adj, C1, C2))
        # T3
        for S0 in orb:
            for C in cl:
                stats["T3"] += 1
                ok = False
                for mv in bits_of(C & ~S0):
                    P = C & ~(1 << mv)
                    if P & ~S0:
                        continue
                    if P and component(S0, bits_of(P)[0], adj) == P:
                        ok = True
                        break
                if not ok:
                    fail.append(("T3", n, adj, S0, C))


def cycle_family(rng, lengths, extra, cross, cap):
    """Disjoint odd cycles, extra vertices, random triangle-free links under a degree cap."""
    n = sum(lengths) + extra
    adj = [0] * n
    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    base = 0
    for L in lengths:
        for k in range(L):
            add(base + k, base + (k + 1) % L)
        base += L
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if not adj[i] >> j & 1]
    rng.shuffle(pairs)
    budget = cross
    for i, j in pairs:
        if budget == 0:
            break
        if adj[i] & adj[j]:
            continue
        if popcount(adj[i]) >= cap or popcount(adj[j]) >= cap:
            continue
        add(i, j)
        budget -= 1
    return n, adj


def main():
    geng = sys.argv[1]
    nmax = int(sys.argv[2])
    rand_n = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else []
    rand_count = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    stats = dict(graphs=0, nonbipartite=0, tight=0, rotations=0, orbits=0, T2pairs=0, T3=0, T4pairs=0)
    fail = []
    per_n = {}
    for n in range(5, nmax + 1):
        out = subprocess.run([geng, "-tcq", str(n)], capture_output=True, text=True).stdout
        c = 0
        for line in out.splitlines():
            nn, adj = parse_g6(line)
            stats["graphs"] += 1
            c += 1
            check_graph(nn, adj, stats, fail)
        per_n[n] = c
    rng = random.Random(20261129)
    for n in rand_n:
        for _ in range(rand_count):
            # random triangle-free graph by random greedy edge insertion, then prune
            adj = [0] * n
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            target = rng.randint(n, 2 * n)
            for i, j in pairs:
                if adj[i] & adj[j]:
                    continue
                if popcount(adj[i]) >= 4 or popcount(adj[j]) >= 4:
                    continue
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                target -= 1
                if target == 0:
                    break
            stats["graphs"] += 1
            check_graph(n, adj, stats, fail)
    fam = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    shapes = 0
    for _ in range(fam):
        k = rng.randint(2, 4)
        lengths = [rng.choice([5, 5, 5, 7]) for _ in range(k)]
        if sum(lengths) > 20:
            lengths = lengths[:3]
        extra = rng.randint(0, 3)
        cross = rng.randint(0, 2 * len(lengths) + extra * 2)
        cap = rng.choice([3, 4, 6])
        n, adj = cycle_family(rng, lengths, extra, cross, cap)
        if n > 22:
            continue
        shapes += 1
        stats["graphs"] += 1
        check_graph(n, adj, stats, fail)
    stats["cycle_family_graphs"] = shapes
    print(json.dumps(dict(exhaustive_connected_triangle_free=per_n, random=dict(orders=rand_n, per_order=rand_count),
                          stats=stats, failures=len(fail)), indent=1))
    for f in fail[:5]:
        print("FAILURE", f)


if __name__ == "__main__":
    main()
