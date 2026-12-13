import Proofs.Parser.ListRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem ev_ref_ok (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (q e : Nat) (t : Spec.PTree Spec.Value) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) (.ok t e))
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [t]) e) x) :
    Eventually (fun n => SQ st src toks n (.ref N :: rest) acc q) x := by
  have : (fun n => SQ st src toks n (.ref N :: rest) acc q) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] q N).bind (kont st src toks n rest acc) := by
    funext n
    exact SQ_ref st src toks n N rest acc q
  rw [this]
  exact eventually_bind hev h

theorem ev_ref_fail (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (q : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) .fail) :
    Eventually (fun n => SQ st src toks n (.ref N :: rest) acc q) .fail := by
  have : (fun n => SQ st src toks n (.ref N :: rest) acc q) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] q N).bind (kont st src toks n rest acc) := by
    funext n
    exact SQ_ref st src toks n N rest acc q
  rw [this]
  exact eventually_bind hev (eventually_const (fun n => rfl))

theorem ev_ref_error (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (q : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) .error) :
    Eventually (fun n => SQ st src toks n (.ref N :: rest) acc q) .error := by
  have : (fun n => SQ st src toks n (.ref N :: rest) acc q) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] q N).bind (kont st src toks n rest acc) := by
    funext n
    exact SQ_ref st src toks n N rest acc q
  rw [this]
  exact eventually_bind hev (eventually_const (fun n => rfl))

theorem ev_ref_none (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (q f : Nat) (h : Spec.run (Spec.grammar st) src toks f [] q N = none) :
    SQ st src toks f (.ref N :: rest) acc q = none := by
  rw [SQ_ref, h]
  rfl

theorem ev_tok_yes (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk : Spec.kindAt toks p = some k)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) x) :
    Eventually (fun n => SQ st src toks n (.tok k :: rest) acc p) x := by
  have : (fun n => SQ st src toks n (.tok k :: rest) acc p) = fun n =>
      SQ st src toks n rest (acc ++ [.tok p]) (p + 1) := by
    funext n
    rw [SQ_tok]
    simp [hk]
  rw [this]
  exact h

theorem ev_tok_no (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (hk : Spec.kindAt toks p ≠ some k) :
    Eventually (fun n => SQ st src toks n (.tok k :: rest) acc p) .fail := by
  refine eventually_const (fun n => ?_)
  rw [SQ_tok]
  simp [hk]

theorem sq_opt_seq (n : Nat) (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) :
    SQ st src toks n (.opt (.seq items) :: rest) acc p =
      (SQ st src toks n items [] p).bind (optRefK st src toks n rest acc p) := by
  simp only [SQ, Spec.execSeq, Spec.exec]
  cases hx : Spec.execSeq src toks (Spec.run (Spec.grammar st) src toks n []) [] items false [] p with
  | none => rfl
  | some res => cases res <;> simp [optRefK, Spec.optRes, SQ, Spec.Peg.isCut]

theorem ev_optseq_ok (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p q : Nat) (t : Spec.PTree Spec.Value) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => SQ st src toks n items [] p) (.ok t q))
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt (some t)]) q) x) :
    Eventually (fun n => SQ st src toks n (.opt (.seq items) :: rest) acc p) x := by
  simp only [sq_opt_seq]
  exact eventually_bind (G := fun n r => optRefK st src toks n rest acc p r) hev h

theorem ev_optseq_fail (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => SQ st src toks n items [] p) .fail)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) x) :
    Eventually (fun n => SQ st src toks n (.opt (.seq items) :: rest) acc p) x := by
  simp only [sq_opt_seq]
  exact eventually_bind (G := fun n r => optRefK st src toks n rest acc p r) hev h

theorem ev_optseq_error (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) (hev : Eventually (fun n => SQ st src toks n items [] p) .error) :
    Eventually (fun n => SQ st src toks n (.opt (.seq items) :: rest) acc p) .error := by
  simp only [sq_opt_seq]
  exact eventually_bind (G := fun n r => optRefK st src toks n rest acc p r) hev
    (eventually_const (fun _ => rfl))

theorem optseq_none (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p f : Nat) (h : SQ st src toks f items [] p = none) :
    SQ st src toks f (.opt (.seq items) :: rest) acc p = none := by
  rw [sq_opt_seq, h]
  rfl

end

theorem lcn_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact ev_ref_error st _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact ev_ref_none st _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a

theorem lcl_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : AgreesL st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact ev_ref_error st _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact ev_ref_none st _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a

end seedbed_python.parser
