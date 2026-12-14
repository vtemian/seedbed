import Proofs.Parser.Optional
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem SQ_forced (n : Nat) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n (.forced k :: rest) acc p =
      if Spec.kindAt toks p = some k then SQ st src toks n rest (acc ++ [.tok p]) (p + 1)
      else some .error := by
  simp only [SQ, Spec.execSeq, Spec.exec]
  split <;> simp [Spec.Peg.isCut]

theorem lift_forced (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks p = some k)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) f Q L r) :
    Agree (fun n => SQ st src toks n (.forced k :: rest) acc p) f Q L r := by
  simp only [SQ_forced, hk, ↓reduceIte]
  exact h

theorem forced_miss (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat)
    (hk : Spec.kindAt toks p ≠ some k) :
    Eventually (fun n => SQ st src toks n (.forced k :: rest) acc p) .error := by
  refine ⟨0, fun n _ => ?_⟩
  beta_reduce
  simp only [SQ_forced, hk, ↓reduceIte]

theorem forced_miss_agree (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat) (offset : Usize)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    (hk : Spec.kindAt toks p ≠ some k) :
    Agree (fun n => SQ st src toks n (.forced k :: rest) acc p) f Q L
      (.Err (.InvalidSyntax offset)) :=
  forced_miss st src toks k rest acc p hk

end

end seedbed_python.parser
