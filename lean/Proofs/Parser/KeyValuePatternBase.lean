import Proofs.Parser.KvPair
import Proofs.Parser.Group
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agreeG_exit_none {T : Type} [Hitty T] {Fa : Nat → Option (Spec.Res Spec.Value)}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit T → Prop} {L Lw : Prop}
    {Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hKf : ∀ n, K n .fail = some .fail) (h : Agree Fa f Q' Lw (.Ok none)) :
    AgreeG (fun n => (Fa n).bind (K n)) f Q L (.Ok none) :=
  eventually_bind h (eventually_const (fun n => hKf n))

theorem agreeG_exit_err {T : Type} [Hitty T] {Fa : Nat → Option (Spec.Res Spec.Value)}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit T → Prop} {L : Prop}
    {Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hKe : ∀ n, K n .error = some .error) (e : error.ParseError)
    (h : Agree Fa f Q' L (.Err e)) :
    AgreeG (fun n => (Fa n).bind (K n)) f Q L (.Err e) := by
  cases e with
  | InvalidSyntax o => exact eventually_bind h (eventually_const (fun n => hKe n))
  | TooDeep o =>
    show (Fa f).bind (K f) = none
    rw [show Fa f = none from h]
    rfl
  | TooLarge => exact h

theorem pair_second (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n q : Nat)
    (N : Spec.Rule) (t : Spec.PTree Spec.Value) (hk : Spec.kindAt toks q = some .Colon) :
    kont st src toks n [.tok .Colon, .ref N] [] (.ok t q) =
      (Spec.run (Spec.grammar st) src toks n [] (q + 1) N).bind
        (kont st src toks n [] ([] ++ [t] ++ [.tok q])) := by
  simp only [kont, SQ_tok, hk, ↓reduceIte, SQ_ref]

end seedbed_python.parser
