import BridgelessContacts
import TertiaryColour

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A separated forest allocation at a global optimum is five-colourable,
with arbitrary numbers and lengths of the recorded cycles. -/
theorem fiveColorOfBridgelessForest {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L)
    (left : Separated G X K) (right : Separated G Y L) :
    ReedResearch.ColorableOn G univ 5 :=
  fiveColorOfExclusiveForest tri o f
    (fun _ ix _ si => bridgelessContacts tri cap o f right ix (mem_of_mem_erase si))
    (fun _ iy _ si => bridgelessContacts tri cap o.symm f.swap left iy (mem_of_mem_erase si))

end ClosureResearch
