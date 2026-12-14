import Proofs.Parser.CompForIfClause
import Proofs.Parser.WhileAlt
import Proofs.Parser.LoopTryBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forTail : List (Spec.Peg Spec.Rule) :=
  [.tok .KwIn, .cut, .ref .star_expressions, .tok .Colon, .opt Spec.Peg.never, .ref .block,
    .opt (.ref .else_block)]

def forAlt0 : Spec.Peg Spec.Rule := .seq (.tok .KwFor :: .ref .star_targets :: forTail)

def forAlt1 : Spec.Peg Spec.Rule := .seq (.tok .KwAsync :: .tok .KwFor :: .ref .star_targets :: forTail)

theorem for_body (st : Spec.Stubs) : (Spec.grammar st).body .for_stmt =
    .choice ([forAlt0] ++ [forAlt1]) := rfl

theorem for_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .for_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem SQx_optnever (i n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) :
    SQx st src toks i n (.opt Spec.Peg.never :: rest) acc p = SQx st src toks i n rest (acc ++ [.opt none]) p := by
  simp [SQx, SQ, Spec.execSeq, Spec.exec, Spec.Peg.never, Spec.optRes, Spec.execChoice, Spec.Peg.isCut]

theorem SQCx_eq_SQx (i n : Nat) (items : List (Spec.Peg Spec.Rule)) (hc : ∀ e ∈ items, e.isCut = false)
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQCx st src toks i n items acc p = SQx st src toks i n items acc p := by
  induction items generalizing acc p with
  | nil => rfl
  | cons e rest ih =>
    have he : e.isCut = false := hc e (List.mem_cons_self)
    have hr : ∀ e' ∈ rest, e'.isCut = false := fun e' h => hc e' (List.mem_cons_of_mem _ h)
    simp only [SQCx, SQC, SQx, SQ, Spec.execSeq, he, Bool.or_false, Option.bind_assoc]
    congr 1
    funext res
    cases res with
    | ok t q =>
      have := ih hr (acc ++ [t]) q
      simpa [SQCx, SQC, SQx, SQ] using this
    | fail => simp [chooseNext]
    | cutFail => simp [chooseNext]
    | error => simp [chooseNext]

theorem SQx_cut' (i n : Nat) (rest : List (Spec.Peg Spec.Rule)) (hc : ∀ e ∈ rest, e.isCut = false)
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQx st src toks i n (.cut :: rest) acc p = SQx st src toks i n rest (acc ++ [.empty]) p := by
  rw [SQx_cut, SQCx_eq_SQx st src toks i n rest hc]

end

end seedbed_python.parser
