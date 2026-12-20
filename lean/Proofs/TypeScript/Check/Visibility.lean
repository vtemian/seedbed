import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Check.Correct
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript seedbed_typescript.parser

theorem CheckResult.unique {v : Option Initial.Violation}
    {x y : core.result.Result Unit CheckError} (hx : CheckResult v x) (hy : CheckResult v y) :
    x = y := by
  cases x <;> cases y
  all_goals repeat cases ‹CheckError›
  all_goals simp_all [CheckResult, UScalar.eq_equiv]

theorem check_same_meaning (src : Slice U8) (left right : tree.Tree) {v : Initial.Node}
    (hl : Means (specSource src) left.arena left.root v)
    (hr : Means (specSource src) right.arena right.root v) :
    check src left = check src right := by
  obtain ⟨_, el, pl⟩ := file.result_of_spec (check_correct src left hl)
  obtain ⟨_, er, pr⟩ := file.result_of_spec (check_correct src right hr)
  rw [el, er, pl.unique pr]

theorem check_grow (src : Slice U8) (file : tree.Tree) {v : Initial.Node}
    (h : Means (specSource src) file.arena file.root v) (arena : tree.Arena)
    (ha : file.arena.nodes.val <+: arena.nodes.val) :
    check src file = check src { file with arena } :=
  check_same_meaning src _ _ h (h.grow ha)

end seedbed_typescript.check
