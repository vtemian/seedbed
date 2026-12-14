import Proofs.Parser.StarTwsaBase
import Proofs.Parser.PrimaryAlts
import Proofs.Parser.PrimaryCalls
import Proofs.Parser.LookaheadInst
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def lookK (T : Spec.PTree Spec.Value) (q' : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok _ _ => some .fail
  | .fail => some (.ok T q')
  | .cutFail => some (.ok T q')
  | .error => some .error

theorem SQ_nlook (n : Nat) (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n [.notAhead (.ref N)] acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (lookK (.seq (acc ++ [.empty])) p) := by
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor]
  cases h : Spec.run (Spec.grammar st) src toks n [] p N with
  | none => rfl
  | some res => cases res <;> simp [lookK, Spec.notAheadRes]

theorem lk_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (T : Spec.PTree Spec.Value) (q' : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : FollowAns st (specSrc src) (specToks toks) q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q .t_lookahead).bind
      (lookK T q')) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [lookK, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q .t_lookahead).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

theorem lk_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q : Nat) (T : Spec.PTree Spec.Value) (q' : Nat)
    (a : SpecAns st (specSrc src) (specToks toks) N q .noMatch) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (lookK T q')) (.ok T q') :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simp [lookK, resOf]))

theorem lk_some (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q : Nat) (T : Spec.PTree Spec.Value) (q' q2 : Nat) (w : Spec.Value)
    (a : SpecAns st (specSrc src) (specToks toks) N q (.matched w q2)) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (lookK T q')) .fail :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simp [lookK, resOf]))

theorem attribute_ctx_means (ctx : tree.ExprContext) (l : View) (id left : tree.NodeId) (attr range : text.TextRange) (lv : Spec.Node)
    (hid : id.val = l.nodes.length) (hl : Means l left lv) :
    Means (l.push ⟨.Expr (.Attribute left attr ctx), range⟩) id
      (.attribute lv (specSpan attr) ctx (specSpan range)) := by
  obtain ⟨k, hk⟩ := hl
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Expr (.Attribute left attr ctx), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k left =
    some lv from meaning_le (View.Sub.push l _) k left lv hk]
  rfl

theorem subscript_ctx_means (ctx : tree.ExprContext) (l : View) (id value slice' : tree.NodeId) (range : text.TextRange)
    (vv sv : Spec.Node) (hid : id.val = l.nodes.length) (hv : Means l value vv) (hs : Means l slice' sv) :
    Means (l.push ⟨.Expr (.Subscript value slice' ctx), range⟩) id (.subscript vv sv ctx (specSpan range)) := by
  obtain ⟨k1, h1⟩ := hv
  obtain ⟨k2, h2⟩ := hs
  refine ⟨max k1 k2 + 1, ?_⟩
  have e1 : meaning ⟨l.nodes ++ [⟨.Expr (.Subscript value slice' ctx), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max k1 k2) value = some vv :=
    meaning_le_gen (View.Sub.push l _) k1 _ (Nat.le_max_left _ _) value vv h1
  have e2 : meaning ⟨l.nodes ++ [⟨.Expr (.Subscript value slice' ctx), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max k1 k2) slice' = some sv :=
    meaning_le_gen (View.Sub.push l _) k2 _ (Nat.le_max_right _ _) slice' sv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, e1, e2]
  rfl

end seedbed_python.parser
