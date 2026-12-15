import Proofs.Parser.Lookahead
import Proofs.Parser.DefinitionTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ftcAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Newline, Spec.Peg.never, .ahead (.seq [.tok .Newline, .tok .Indent])]

def ftcLast : Spec.Peg Spec.Rule := .seq [Spec.Peg.never]

theorem parse_func_type_comment_eq :
    definition.parse_func_type_comment = viaDescend noMatchFn := by
  funext src s pos x
  unfold definition.parse_func_type_comment viaDescend noMatchFn
  rfl

theorem ftc_body (st : Spec.Stubs) : (Spec.grammar st).body .func_type_comment =
    .choice ([ftcAlt] ++ [ftcLast]) := rfl

theorem ftc_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .func_type_comment = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem ftc_alt_fail (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    cx st src toks p n ftcAlt = some .fail := by
  unfold cx ftcAlt
  simp only [Spec.exec, Spec.execSeq, Spec.Peg.never, Spec.execChoice]
  split <;> simp [Spec.Peg.isCut]

theorem ftc_last_fail (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    cx st src toks p n ftcLast = some .fail := by
  unfold cx ftcLast
  simp [Spec.exec, Spec.execSeq, Spec.Peg.never, Spec.execChoice]

theorem ftc_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) : RawSpec st toks src .func_type_comment noMatchFn x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .func_type_comment _ x pos s (fun _ => some .fail) (fun n => ?_)
    hg hml hm hms ?_
  · rw [chain_run st _ _ .func_type_comment pos.val [ftcAlt] ftcLast (ftc_not_leftRec st) (ftc_body st) n]
    simp [chainTo, ftc_alt_fail, ftc_last_fail, chooseNext]
  · intro s1 hg1 hml1 hm1 hms1
    unfold noMatchFn
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg1, Grow.refl _, trivial, trivial, ⟨hm1, hms1⟩, eventually_const (fun _ => rfl)⟩

theorem parse_func_type_comment_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) :
    RuleSpec st toks src .func_type_comment definition.parse_func_type_comment b := by
  rw [parse_func_type_comment_eq]
  exact desc_rule_step st toks src .func_type_comment noMatchFn b
    (fun c _ => ftc_raw_step st toks src c)

end seedbed_python.parser
