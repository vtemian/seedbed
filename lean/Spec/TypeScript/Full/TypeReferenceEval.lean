import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation} {t : Token}

private def referenceParts : Node → Option (Node × Option (Items Node))
  | .mk _ .typeReference (.child name (.optionalMany args .nil)) _ => some (name, args)
  | _ => none

theorem Node.reference_eq_iff {a b : Node} {xs ys : Option Delimited} :
    Node.reference ctx a xs stop = Node.reference ctx b ys stop ↔
      a = b ∧ xs.map Delimited.items = ys.map Delimited.items := by
  constructor
  · intro h
    have eq : some (a, xs.map Delimited.items) = some (b, ys.map Delimited.items) :=
      congrArg referenceParts h
    simpa using eq
  · rintro ⟨rfl, h⟩
    simp [Node.reference, h]

theorem attachedTypeArguments_result {r : Rule} (label : Alternative r)
    (active : enabled r label ctx = true)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (attachedTypeArguments label) =
      if t.precedingLineBreak then .fail .miss
      else markReply r label.val pos (call .type_arguments ctx pos) := by
  rw [attachedTypeArguments, eval_tag, ite_eq_left active, eval, eval, peek_guard _ hs]
  cases t.precedingLineBreak <;> cases ha : call .type_arguments ctx pos <;>
    simp [eval_ref, ha, markReply, Derivation.append]

theorem typeReference_lineBreak {name : Node}
    (head : call .entity_name ctx pos = .hit name stop tr)
    (hs : scan src stop .normal ctx.mode = .ok t) (hb : t.precedingLineBreak = true) :
    eval src call ctx pos typeReference =
      .hit (Node.reference ctx name none stop) stop
        { tr with marks := ⟨.type_reference, "entity", pos, stop⟩ :: tr.marks } := by
  rw [typeReference, eval_mapWithContext, eval, eval_tag, ite_eq_left (by rfl), eval_ref, head]
  simp [eval_opt, attachedTypeArguments_result (r := .type_reference) ⟨"arguments", by decide⟩
    (by rfl) hs, hb, markReply,
    optReply, eval_seq, eval_here, bindReply, Derivation.append]

theorem typeReference_hit
    (hit : eval src call ctx pos typeReference = .hit value stop tr) :
    ∃ name q first t args, call .entity_name ctx pos = .hit name q first ∧
      scan src q .normal ctx.mode = .ok t ∧ value = Node.reference ctx name args stop ∧
      let head := { first with marks := ⟨.type_reference, "entity", pos, q⟩ :: first.marks }
      match args with
      | none => stop = q ∧ tr = head ∧
          (t.precedingLineBreak = true ∨ call .type_arguments ctx q = .fail .miss)
      | some a => t.precedingLineBreak = false ∧ ∃ inner,
          call .type_arguments ctx q = .hit a stop inner ∧
          tr = head.append { inner with marks := ⟨.type_reference, "arguments", q, stop⟩ :: inner.marks } := by
  obtain ⟨⟨name, args, last⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, ht, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, first, hc, rfl⟩ := eval_tag_hit.mp hh
  obtain ⟨_, _, _, ha, he, rfl⟩ := eval_seq_hit.mp ht
  rw [eval_here] at he
  cases he
  cases hs : scan src q .normal ctx.mode with
  | error =>
    rw [eval_opt, attachedTypeArguments, eval_tag, ite_eq_left (by rfl)] at ha
    simp [eval, hs, optReply, markReply] at ha
  | ok t =>
    refine ⟨name, q, first, t, args, hc, hs, rfl, ?_⟩
    rw [eval_opt, attachedTypeArguments_result _ (by rfl) hs] at ha
    cases hb : t.precedingLineBreak with
    | true =>
      simp [hb, optReply] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      simp [Derivation.append]
    | false =>
      cases hl : call .type_arguments ctx q with
      | fail reason =>
        cases reason <;> simp [hb, hl, markReply, optReply] at ha
        obtain ⟨rfl, rfl, rfl⟩ := ha
        simp [Derivation.append]
      | hit a endPos inner =>
        simp [hb, hl, markReply, optReply] at ha
        obtain ⟨rfl, rfl, rfl⟩ := ha
        simp [Derivation.append]

end Spec.TypeScript.Full
