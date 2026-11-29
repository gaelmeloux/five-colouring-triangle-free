import TriangleFreeSix
open Finset

/-! The original project target `Transition.TriangleFreeFiveGoal` (reference/Obstruction.lean,
sha256 cfca53e0…), restated verbatim with the frozen definitions, is proved by the
development. Elaboration of this file fails if the types differ. -/
example :
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ReedResearch.NoTriangle G → (∀ v, ReedResearch.deg G v ≤ 6) →
      ReedResearch.ColorableOn G univ 5 :=
  ClosureResearch.triangleFreeFiveGoal
