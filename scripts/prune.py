"""Prune the playground file to the declarations used by the final proof term.

usage: prune.py PLAYGROUND EXPORT.jsonl OUT [--keep NAME ...] [--stats]

A top-level block is kept iff its declared name (with namespace prefix) or a generated
child (`.match_1`, `.eq_1`, `.mk`, ...) occurs in the exported proof closure.
Namespace / section / variable / open / omit / set_option lines are always kept.
Comments, docstrings and blank lines are removed.
"""
import json
import re
import sys

START = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)")
PREFIX_LINE = re.compile(r"^(omit\b.*\bin|set_option\b.*\bin|open\b.*\bin|@\[[^\]]*\])\s*$")
SCOPE = re.compile(r"^(namespace|section|end|variable|open|omit|set_option|noncomputable section|universe)\b")


def closure_names(path):
    names, decls = {}, []
    for line in open(path):
        o = json.loads(line)
        if "in" in o:
            if "str" in o:
                names[o["in"]] = (o["str"]["pre"], o["str"]["str"])
            else:
                names[o["in"]] = (o["num"]["pre"], str(o["num"]["i"]))
            continue
        for k, v in o.items():
            if isinstance(v, dict) and "name" in v and k in ("thm", "def", "defn", "axiom", "opaque", "quot", "inductive", "ctor", "rec"):
                decls.append(v["name"])
            if k == "inductive" and isinstance(v, dict):
                for t in v.get("types", []):
                    if isinstance(t, dict) and "name" in t:
                        decls.append(t["name"])
                for c in v.get("ctors", []) + v.get("recs", []):
                    if isinstance(c, dict) and "name" in c:
                        decls.append(c["name"])

    def full(i):
        parts = []
        while i in names:
            p, s = names[i]
            parts.append(s)
            i = p
        return ".".join(reversed(parts))

    out = set()
    for d in decls:
        n = full(d)
        m = re.match(r"_private\.[^.]+(?:\.[^.]+)*?\.0\.(.*)", n)
        out.add(m.group(1) if m else n)
    return out


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
            continue
        out.append(text[i])
        i += 1
    lines = [l.rstrip() for l in "".join(out).split("\n")]
    return "\n".join(l for l in lines if l.strip()) + "\n"


def main():
    src, export, dest = sys.argv[1:4]
    keep_extra = set(sys.argv[sys.argv.index("--keep") + 1:]) if "--keep" in sys.argv else set()
    used = closure_names(export)
    text = strip_comments(open(src).read())
    lines = text.split("\n")
    ns = []
    blocks = []  # (kind, name, lines)
    cur = None
    pending = []
    for line in lines:
        if not line:
            continue
        top = not line[0].isspace()
        m = START.match(line) if top else None
        if top and PREFIX_LINE.match(line):
            if cur:
                blocks.append(cur)
                cur = None
            pending.append(line)
            continue
        if m:
            if cur:
                blocks.append(cur)
            cur = ["decl", (list(ns), m.group(2)), pending + [line]]
            pending = []
            continue
        if top and SCOPE.match(line):
            if cur:
                blocks.append(cur)
                cur = None
            blocks.append(["scope", None, pending + [line]])
            pending = []
            w = line.split()
            if w[0] == "namespace":
                ns.append(w[1])
            elif w[0] == "end" and len(w) > 1 and ns and ns[-1] == w[1]:
                ns.pop()
            continue
        if top and line.startswith(("#", "import")):
            if cur:
                blocks.append(cur)
                cur = None
            blocks.append(["scope", None, [line]])
            continue
        if cur is None:
            blocks.append(["scope", None, pending + [line]])
            pending = []
        else:
            cur[2].append(line)
    if cur:
        blocks.append(cur)
    items, dropped = [], []
    for kind, info, body in blocks:
        if kind == "scope":
            if body[0].startswith("#"):
                continue
            items.append(["scope", "\n".join(body)])
            continue
        nss, name = info
        full = ".".join(nss + [name])
        hit = full in used or any(u.startswith(full + ".") for u in used) or full in keep_extra
        if hit:
            items.append(["decl", "\n".join(body)])
        else:
            dropped.append(full)
    # remove section/namespace blocks that no longer contain any declaration
    changed = True
    while changed:
        changed = False
        stack = []
        for idx, (kind, item) in enumerate(items):
            first = item.split("\n")[0]
            if kind == "scope" and re.match(r"^(section|namespace|noncomputable section)\b", first):
                stack.append((idx, False))
            elif kind == "scope" and re.match(r"^end\b", first) and stack:
                start, has = stack.pop()
                if not has:
                    del items[start:idx + 1]
                    changed = True
                    break
                if stack:
                    stack[-1] = (stack[-1][0], True)
            elif kind == "decl" and stack:
                stack[-1] = (stack[-1][0], True)
    kept = [item for _, item in items]
    out = "\n".join(kept) + "\n"
    open(dest, "w").write(out)
    if "--stats" in sys.argv:
        print("closure names:", len(used))
        print("blocks:", sum(1 for b in blocks if b[0] == "decl"), "dropped:", len(dropped))
        print("bytes after strip:", len(text.encode()), "after prune:", len(out.encode()), "lines:", out.count("\n"))
        print("dropped sample:", dropped[:15])


if __name__ == "__main__":
    main()
