import Lake.Check.Compare
import Lake.Check.Axioms

/-!
Runs the `compare_statements` and `check_axioms` steps of `lake comparator` on two exports,
by calling the very functions `Lake.CLI.Check.verifyMatch` calls (`Lake.Check.compareAt`,
`Lake.Check.checkAxioms`) with the same target lists (`primitiveTargets`, theorem names and
permitted axioms). Only the sandboxed build/export plumbing is replaced.

usage: lean --run scripts/CompareLocal.lean CHALLENGE.ndjson SOLUTION.ndjson
-/

open Lean

def primitiveTargets : Array Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq,
  ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String,
  set_option linter.deprecated false in ``String.mk,
  ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam]

def theoremNames : Array Name := #[`mathlib_triangleFree_maxDegreeSix_fiveColorable, `mathlib_triangleFree_maxDegreeSix_chromaticNumber_le]
def legalAxioms : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

def main (args : List String) : IO UInt32 := do
  let [c, s] := args | IO.eprintln "usage: CompareLocal CHALLENGE SOLUTION"; return 2
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk c .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk s .read)
  IO.println s!"challenge constants: {challenge.constMap.size}"
  IO.println s!"solution constants:  {solution.constMap.size}"
  match Lake.Check.compareAt challenge solution (theoremNames ++ legalAxioms) #[] primitiveTargets with
  | .error e => IO.println s!"compare_statements: FAILURE: {e}"; return 1
  | .ok () => IO.println "compare_statements: success"
  match Lake.Check.checkAxioms solution theoremNames #[] legalAxioms with
  | .error e => IO.println s!"check_axioms: FAILURE: {e}"; return 1
  | .ok () => IO.println "check_axioms: success"
  let used := Lake.Check.usedAxioms solution
  IO.println s!"axioms used by the exported closure: {used.toList.map (·.1)}"
  return 0
