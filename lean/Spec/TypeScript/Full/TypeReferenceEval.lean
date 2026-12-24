import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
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
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (attachedTypeArguments label) =
      if t.precedingLineBreak then .fail .miss
      else markReply r label.val pos (call .type_arguments ctx pos) := by
  rw [attachedTypeArguments, Doc.eval_tag, ite_eq_left active, Doc.eval, Doc.eval, Doc.peek_guard _ hs]
  cases t.precedingLineBreak <;> cases ha : call .type_arguments ctx pos <;>
    simp [Doc.eval_ref, ha, markReply, Derivation.append]

theorem typeReference_lineBreak {name : Node}
    (head : call .entity_name ctx pos = .hit name stop tr)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t) (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos typeReference =
      .hit (Node.reference ctx name none stop) stop
        { tr with marks := ⟨.type_reference, "entity", pos, stop⟩ :: tr.marks } := by
  rw [typeReference, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, head]
  simp [Doc.eval_opt, attachedTypeArguments_result (r := .type_reference) ⟨"arguments", by decide⟩
    (by rfl) hs, hb, markReply,
    optReply, Doc.eval_seq, Doc.eval_here, bindReply, Derivation.append]

theorem typeReference_hit
    (hit : Doc.eval src.entry src.bytes call ctx pos typeReference = .hit value stop tr) :
    ∃ name q first t args, call .entity_name ctx pos = .hit name q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok t ∧ value = Node.reference ctx name args stop ∧
      let head := { first with marks := ⟨.type_reference, "entity", pos, q⟩ :: first.marks }
      match args with
      | none => stop = q ∧ tr = head ∧
          (t.precedingLineBreak = true ∨ call .type_arguments ctx q = .fail .miss)
      | some a => t.precedingLineBreak = false ∧ ∃ inner,
          call .type_arguments ctx q = .hit a stop inner ∧
          tr = head.append { inner with marks := ⟨.type_reference, "arguments", q, stop⟩ :: inner.marks } := by
  obtain ⟨⟨name, args, last⟩, h, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, first, hc, rfl⟩ := Doc.eval_tag_hit.mp hh
  obtain ⟨_, _, _, ha, he, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_here] at he
  cases he
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | error =>
    rw [Doc.eval_opt, attachedTypeArguments, Doc.eval_tag, ite_eq_left (by rfl)] at ha
    simp [Doc.eval, hs, optReply, markReply] at ha
  | ok t =>
    refine ⟨name, q, first, t, args, hc, hs, rfl, ?_⟩
    rw [Doc.eval_opt, attachedTypeArguments_result _ (by rfl) hs] at ha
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
