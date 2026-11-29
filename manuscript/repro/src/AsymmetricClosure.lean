import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace ClosureResearch.AsymmetricClosure

/-! Finite slice calculation for the 17 vertices of the distinct-closure core.
The three private paths of moving pentagons are 8--10, 11--13, and 14--16.
False and true denote respectively the path-side and opposite slice. -/

def edges : List (Nat × Nat) :=
  [(0,1),(0,4),(0,7),(1,2),(2,3),(3,4),(3,7),
   (4,5),(4,10),(5,6),(5,8),(5,13),(6,7),(6,11),(6,16),(7,14),
   (8,9),(9,10),(11,12),(12,13),(14,15),(15,16)]

def pentagons : List (List Nat) :=
  [[0,1,2,3,4],[0,1,2,3,7],[4,5,8,9,10],[5,6,11,12,13],[6,7,14,15,16]]

/-- Only the designated weak end of the path can use the opposite slice.
The four transfer sites 4--7 can use either slice. -/
def side (weakLeft released h m n z : Bool) : Nat → Bool
  | 0 => weakLeft && released
  | 3 => !weakLeft && released
  | 4 => h
  | 5 => m
  | 6 => n
  | 7 => z
  | 8 | 9 | 10 | 14 | 15 | 16 => true
  | _ => false

/-- A bipartite slice cannot contain a whole listed pentagon. -/
def admissible (s : Nat → Bool) (hole : Option Nat) : Bool :=
  pentagons.all fun p =>
    p.any (fun v => hole == some v) || (p.any s && p.any (fun v => !(s v)))

def coreCost (s : Nat → Bool) (hole : Option Nat) : Nat :=
  (edges.map fun (u,v) => (hole != some u && hole != some v && s u == s v).toNat).sum

/-- Native private lists force at least one hole. -/
theorem nativeFullBlocked (h m n z : Bool) :
    admissible (side false false h m n z) none = false := by
  cases h <;> cases m <;> cases n <;> cases z <;> decide

/-- A single hole in the native lists costs at least twelve core edges. -/
theorem nativeOneHole (hole : Fin 17) (h m n z : Bool) :
    admissible (side false false h m n z) (some hole.val) = true →
      12 ≤ coreCost (side false false h m n z) (some hole.val) := by
  fin_cases hole <;> cases h <;> cases m <;> cases n <;> cases z <;> decide

/-- For a full core in the native pairing of a single intact asymmetric frame,
its weak end must migrate. Exactly thirteen internal core edges and one
internal attachment at that weak end are then present. -/
theorem weakFullCost (weakLeft released h m n z : Bool) :
    admissible (side weakLeft released h m n z) none = true →
      released = true ∧ coreCost (side weakLeft released h m n z) none + released.toNat = 14 := by
  cases weakLeft <;> cases released <;> cases h <;> cases m <;> cases n <;> cases z <;> decide

private theorem pentagonUncut (a b c d e : Bool) :
    1 ≤ (a == b).toNat + (b == c).toNat + (c == d).toNat +
      (d == e).toNat + (a == e).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Four edge-disjoint pentagons each contribute an internal edge in any cut.
In a crossed pairing twelve ordinary private sites also each pay an attachment. -/
theorem crossedFullBudget (s : Nat → Bool) : 16 ≤ 12 + coreCost s none := by
  have a := pentagonUncut (s 0) (s 1) (s 2) (s 3) (s 4)
  have b := pentagonUncut (s 4) (s 5) (s 8) (s 9) (s 10)
  have c := pentagonUncut (s 5) (s 6) (s 11) (s 12) (s 13)
  have d := pentagonUncut (s 6) (s 7) (s 14) (s 15) (s 16)
  have keep (v : Nat) : ((none : Option Nat) != some v) = true := rfl
  simp [coreCost, edges, keep]
  omega

end ClosureResearch.AsymmetricClosure
