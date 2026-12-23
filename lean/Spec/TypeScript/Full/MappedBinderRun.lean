import Spec.TypeScript.Full.MappedReply

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem binder_inner :
    eval (owner := .mapped_type) src call ctx pos
      (.cut (.seq (.ref .mapped_type_parameter) (opt (.ref .remap)))) =
      bindReply (cutReply pos (call .mapped_type_parameter ctx pos)) fun p q =>
        bindReply (optReply q (call .remap ctx q)) fun name stop => .hit (p, name) stop {} := by
  rw [eval_cut, eval_seq, eval_ref]
  simp only [eval_opt, eval_ref]
  cases call .mapped_type_parameter ctx pos with
  | fail why => cases why <;> rfl
  | hit p q first =>
    simp only [bindReply]
    cases call .remap ctx q with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem mapped_close_cut {kind : TokenKind} :
    cutReply pos (typeCloseReply src ctx pos kind) = typeCloseReply src ctx pos kind := by
  cases h : typeCloseReply src ctx pos kind with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed h)

theorem eval_mappedBinder :
    eval src call ctx pos mappedBinder =
      bindReply (typeCloseRequired src ctx pos .leftBracket) fun left q =>
        bindReply (cutReply q (call .mapped_type_parameter ctx q)) fun p u =>
          bindReply (optReply u (call .remap ctx u)) fun name v =>
            bindReply (typeCloseReply src ctx v .rightBracket) fun right stop =>
              .hit ⟨left, (p, name), right⟩ stop {} := by
  rw [mappedBinder, Form.delimited, eval_map, eval_seq,
    eval_requiredRight (kind := .leftBracket) (by decide), typeCloseRequired]
  simp only [eval_seq, binder_inner]
  simp only [eval_cut, eval_typeCloseReply (kind := .rightBracket) (by decide), mapped_close_cut,
    bindReply_assoc, bindReply_pure]

theorem eval_mapped_stop :
    eval (owner := .mapped_type) src (run (incremental extra) src d) ctx pos
      (checkedStop (.ref .terminator)) = checkedStopReply src ctx pos d := by
  have eq : run (incremental extra) src d .terminator = run grammar src d .terminator :=
    incremental_available (extra := extra) (src := src) (entry := none)
      (depth := d) (r := .terminator) rfl
  rw [← eval_checkedStop (r := .mapped_type), checkedStop]
  simp only [eval_opt, eval, eq]

abbrev MappedContent := Option Node × Enclosed (Node × Option Node) ×
  Option Node × Option Node × Nat × Items Node

def MappedInput.finish (r : MappedInput) (start : Nat) (body : MappedContent) (pos : Nat) :
    Reply Node :=
  let (ro, key, question, ty, _, ms) := body
  r.close ⟨start, ro, key.value.1, key.value.2, question, ty⟩ ms pos

theorem eval_mappedBody (r : MappedInput) (left : Token) :
    bindReply (eval r.src r.call r.ctx left.span.stop mappedBody)
      (r.finish left.span.start) = r.front left := by
  have ro : r.call .readonly_modifier = run grammar r.src r.depth .readonly_modifier :=
    incremental_available (extra := r.extra) (src := r.src) (entry := none)
      (depth := r.depth) (r := .readonly_modifier) rfl
  have marker : r.call .optional_modifier = run grammar r.src r.depth .optional_modifier :=
    incremental_available (extra := r.extra) (src := r.src) (entry := none)
      (depth := r.depth) (r := .optional_modifier) rfl
  have ending (p : Nat) :
      eval (owner := .mapped_type) r.src r.call r.ctx p (checkedStop (.ref .terminator)) =
        checkedStopReply r.src r.ctx p r.depth := eval_mapped_stop (extra := r.extra)
  simp only [mappedBody, eval_seq, eval_mappedBinder, eval_opt, eval_ref, ending, ro, marker,
    bindReply_assoc, bindReply_pure, MappedInput.finish, MappedInput.front, MappedInput.binder,
    MappedInput.parameter, MappedInput.remap, MappedInput.bracket, MappedInput.marker,
    MappedInput.annotation, MappedInput.ending, MappedInput.members]

end Spec.TypeScript.Full
