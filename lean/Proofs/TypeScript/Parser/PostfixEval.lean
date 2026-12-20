import Proofs.TypeScript.Parser.PostfixForms

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

private def suffixForm : Body .left_hand_side (Node → Node) :=
  .choice
    (.tag ⟨"property", by decide⟩
      (.map (fun (_, key) base =>
        .mk ⟨base.span.start, key.span.stop⟩ (.propertyAccessExpression base key))
        (tok .dot ⋄ Initial.propertyName .normal)))
    (.tag ⟨"call", by decide⟩
      (.map (fun ((types, l), value, q, r) base =>
        let args := Items.mk ⟨l.span.stop, q⟩ value.toList false
        .mk ⟨base.span.start, r.span.stop⟩
          (.callExpression base (types.map Initial.Delimited.items) args))
        (Initial.callHead ⋄ opt (.ref .expression) ⋄ .here ⋄ .cut (tok .rightParen))))

private theorem eval_suffix (src : Source) (ctx : Context) (depth pos : Nat) :
    eval src (run grammar src depth) ctx pos suffixForm = suffixReply src ctx depth pos := by
  rw [suffixForm, eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_opt, eval_here, eval_cut, bindReply_assoc,
    bindReply_pure]
  rfl

private theorem eval_guarded_map {r : Rule} {α β : Type} (src : Source) (call : Call Value)
    (ctx : Context) (pos : Nat) (f : α → β) (p : Context → α → Bool) (a : Body r α) :
    eval src call ctx pos (.map f (.guard p a)) =
      bindReply (eval src call ctx pos a) (fun x q =>
        if p ctx x then .hit (f x) q {} else .fail .miss) := by
  rw [eval, eval]
  cases eval src call ctx pos a with
  | fail => rfl
  | hit v q tr => cases hp : p ctx v <;> simp [hp, bindReply, Derivation.append]

private def allowed (base : Node) (rest : List (Node → Node)) : Bool :=
  match base.kind with
  | .jsxSelfClosingElement .. => rest.isEmpty
  | _ => true

private theorem guard_step (base : Node) (rest : List (Node → Node)) (stop : Nat) :
    (if allowed base rest then Reply.hit (rest.foldl (fun x f => f x) base) stop {}
      else .fail .miss) =
    (if isJsx base && (base.span.stop != base.span.stop || !rest.isEmpty) then .fail .miss
      else .hit (rest.foldl (fun x f => f x) base) stop {}) := by
  unfold allowed isJsx
  cases base.kind <;> simp

theorem run_left (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .left_hand_side ctx pos = leftReply src ctx depth pos := by
  change eval (owner := .left_hand_side) src (run grammar src depth) ctx pos
    (.map (fun (base, rest) => rest.foldl (fun x (f : Node → Node) => f x) base)
      (.guard (fun _ (base, rest) => allowed base rest)
        (.tag ⟨"primary", by decide⟩ (.ref .primary_expression) ⋄ .many suffixForm))) = _
  rw [eval_guarded_map, eval_seq, eval_tag, ite_eq_left (by rfl), eval_ref]
  simp only [eval_many, eval_suffix, bindReply_assoc, bindReply_pure, guard_step]
  rfl

theorem suffixes_next {step : Nat → Reply (Node → Node)} {pos q : Nat} {f : Node → Node}
    {tr : Derivation} (root base : Node) (n : Nat) (h : step pos = .hit f q tr)
    (hp : pos < q) (hb : root.span.stop < (f base).span.stop) :
    suffixesReply root base (gather step pos (n + 1)) =
      bindReply (.hit () q tr) (fun _ _ => suffixesReply root (f base) (gather step q n)) := by
  rw [gather, h]
  cases he : gather step q n <;> cases hj : isJsx root <;>
    simp [suffixesReply, bindReply, he, hj, Nat.not_le.mpr hp, hb.ne', Derivation.append]

end seedbed_typescript.parser.postfix
