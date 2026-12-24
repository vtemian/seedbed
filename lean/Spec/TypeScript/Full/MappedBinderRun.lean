import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.MappedReply

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem binder_inner :
    Doc.eval (owner := .mapped_type) src.entry src.bytes call ctx pos
      (.cut (.seq (.ref .mapped_type_parameter) (opt (.ref .remap)))) =
      bindReply (cutReply pos (call .mapped_type_parameter ctx pos)) fun p q =>
        bindReply (optReply q (call .remap ctx q)) fun name stop => .hit (p, name) stop {} := by
  rw [Doc.eval_cut, Doc.eval_seq, Doc.eval_ref]
  simp only [Doc.eval_opt, Doc.eval_ref]
  cases call .mapped_type_parameter ctx pos with
  | fail why => cases why <;> rfl
  | hit p q first =>
    simp only [cutReply, bindReply]
    cases call .remap ctx q with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem mapped_close_cut {kind : TokenKind} :
    cutReply pos (typeCloseReply src ctx pos kind) = typeCloseReply src ctx pos kind := by
  cases h : typeCloseReply src ctx pos kind with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed h)

theorem eval_mappedBinder :
    Doc.eval src.entry src.bytes call ctx pos mappedBinder =
      bindReply (typeCloseRequired src ctx pos .leftBracket) fun left q =>
        bindReply (cutReply q (call .mapped_type_parameter ctx q)) fun p u =>
          bindReply (optReply u (call .remap ctx u)) fun name v =>
            bindReply (typeCloseReply src ctx v .rightBracket) fun right stop =>
              .hit ⟨left, (p, name), right⟩ stop {} := by
  rw [mappedBinder, Form.delimited, Doc.eval_map, Doc.eval_seq,
    eval_requiredRight (src := src) (kind := .leftBracket) (by decide), typeCloseRequired]
  simp only [Doc.eval_seq, bindReply_assoc, bindReply_pure]
  congr 1
  funext x q
  rw [binder_inner]
  simp only [Doc.eval_cut, eval_typeCloseReply (src := src) (kind := .rightBracket) (by decide), mapped_close_cut,
    bindReply_assoc, bindReply_pure]

theorem eval_mapped_stop :
    Doc.eval (owner := .mapped_type) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (checkedStop (.ref .terminator)) = Read.checkedStopReply src ctx pos d := by
  have eq : Read.run (incremental extra) src d .terminator = Read.run grammar src d .terminator :=
    Read.incremental_available (extra := extra) (src := src)
      (depth := d) (r := .terminator) rfl
  rw [← Read.eval_checkedStop (src := src) (r := .mapped_type), checkedStop]
  simp only [Doc.eval_opt, Doc.eval, eq]

abbrev MappedContent := Option Node × Enclosed (Node × Option Node) ×
  Option Node × Option Node × Nat × Items Node

def MappedInput.finish (r : MappedInput) (start : Nat) (body : MappedContent) (pos : Nat) :
    Reply Node :=
  let (ro, key, question, ty, _, ms) := body
  r.close ⟨start, ro, key.value.1, key.value.2, question, ty⟩ ms pos

theorem eval_mappedBody (r : MappedInput) (left : Token) :
    bindReply (Doc.eval r.src.entry r.src.bytes r.call r.ctx left.span.stop mappedBody)
      (r.finish left.span.start) = r.front left := by
  have ro : r.call .readonly_modifier = Read.run grammar r.src r.depth .readonly_modifier :=
    Read.incremental_available (extra := r.extra) (src := r.src)
      (depth := r.depth) (r := .readonly_modifier) rfl
  have marker : r.call .optional_modifier = Read.run grammar r.src r.depth .optional_modifier :=
    Read.incremental_available (extra := r.extra) (src := r.src)
      (depth := r.depth) (r := .optional_modifier) rfl
  have ending (p : Nat) :
      Doc.eval (owner := .mapped_type) r.src.entry r.src.bytes r.call r.ctx p (checkedStop (.ref .terminator)) =
        Read.checkedStopReply r.src r.ctx p r.depth := eval_mapped_stop (src := r.src) (extra := r.extra)
  simp only [mappedBody, Doc.eval_seq, eval_mappedBinder (src := r.src), Doc.eval_opt, Doc.eval_ref, ending, ro, marker,
    bindReply_assoc, bindReply_pure, MappedInput.finish, MappedInput.front]
  rfl

end Spec.TypeScript.Full
