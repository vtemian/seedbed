import Proofs.Parser.TLookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_tprimary_eq : target.parse_t_primary = parseLR .TPrimary := by
  funext src s pos x
  unfold target.parse_t_primary parseLR
  rfl

def aheadK (T : Spec.PTree Spec.Value) (q' : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok _ _ => some (.ok T q')
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem SQ_ahead (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n [.ahead (.ref N)] acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (aheadK (.seq (acc ++ [.empty])) p) := by
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor]
  cases h : Spec.run (Spec.grammar st) src toks n [] p N with
  | none => rfl
  | some res => cases res <;> simp [aheadK, Spec.aheadRes]

theorem ak_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (T : Spec.PTree Spec.Value) (q' : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : FollowAns st (specSrc src) (specToks toks) q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q .t_lookahead).bind
      (aheadK T q')) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [aheadK, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q .t_lookahead).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

theorem ak_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (q : Nat) (T : Spec.PTree Spec.Value) (q' : Nat)
    (a : SpecAns st (specSrc src) (specToks toks) .t_lookahead q .noMatch) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q .t_lookahead).bind
      (aheadK T q')) .fail :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simp [aheadK, resOf]))

theorem ak_some (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (q : Nat) (T : Spec.PTree Spec.Value) (q' q2 : Nat) (w : Spec.Value)
    (a : SpecAns st (specSrc src) (specToks toks) .t_lookahead q (.matched w q2)) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q .t_lookahead).bind
      (aheadK T q')) (.ok T q') :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simp [aheadK, resOf]))

theorem tp_attr_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q k i : Nat)
    (a : Spec.Node) :
    (Spec.grammar st).action src toks .t_primary p q
      (.alt 0 (.seq [.val (.node a), .tok k, .tok i, .empty])) =
      .node (.attribute a (Spec.tokSpan toks i) .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tPrimaryAction]

theorem tp_sub_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q k j : Nat)
    (a b : Spec.Node) :
    (Spec.grammar st).action src toks .t_primary p q
      (.alt 1 (.seq [.val (.node a), .tok k, .val (.node b), .tok j, .empty])) =
      .node (.subscript a b .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tPrimaryAction]

theorem tp_gen_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (a b : Spec.Node) :
    (Spec.grammar st).action src toks .t_primary p q
      (.alt 2 (.seq [.val (.node a), .val (.node b), .empty])) =
      .node (.call a [b] [] (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tPrimaryAction]

theorem tp_call_none_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q k1 k2 : Nat)
    (a : Spec.Node) :
    (Spec.grammar st).action src toks .t_primary p q
      (.alt 3 (.seq [.val (.node a), .tok k1, .opt none, .tok k2, .empty])) =
      .node (.call a [] [] (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tPrimaryAction]

theorem tp_call_some_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q k1 k2 : Nat)
    (a : Spec.Node) (xs ks : List Spec.Node) :
    (Spec.grammar st).action src toks .t_primary p q
      (.alt 3 (.seq [.val (.node a), .tok k1, .opt (some (.val (.args xs ks))), .tok k2, .empty])) =
      .node (.call a xs ks (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tPrimaryAction]

theorem tp_atom_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (a : Spec.Node) :
    (Spec.grammar st).action src toks .t_primary p q (.alt 4 (.seq [.val (.node a), .empty])) =
      .node a := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tPrimaryAction]

end seedbed_python.parser
