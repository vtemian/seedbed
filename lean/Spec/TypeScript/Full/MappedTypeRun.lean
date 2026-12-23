import Spec.TypeScript.Full.MappedBinderRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {left : Token}

theorem eval_mappedType :
    eval src (run (incremental extra) src d) ctx pos mappedType =
      mappedTypeReply src d extra ctx pos := by
  let r : MappedInput := ⟨src, d, extra, ctx⟩
  rw [mappedType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, Form.delimited,
    eval, eval, eval_mappedOpen, mappedTypeReply]
  cases mappedOpening src ctx pos with
  | none => rfl
  | some left =>
    dsimp only
    rw [eval, eval_cut, ← eval_mappedBody r left]
    simp only [r, MappedInput.call, eval_cut, eval_typeCloseReply (kind := .rightBrace)
      (by decide), mapped_close_cut, mappedCover]
    cases eval src (run (incremental extra) src d) ctx left.span.stop mappedBody with
    | fail why => cases why <;> rfl
    | hit value q first =>
      obtain ⟨ro, key, question, ty, ending, members⟩ := value
      simp only [cutReply, bindReply, MappedInput.finish, MappedInput.close]
      cases h : typeCloseReply src ctx q .rightBrace with
      | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed h)
      | hit => simp [cutReply, markReply, prependReply, Enclosed.span, Derivation.append]

theorem run_incremental_mapped_type (d : Nat) (on : extra .mapped_type = true) :
    run (incremental extra) src (d + 1) .mapped_type ctx pos =
      mappedTypeReply src d extra ctx pos := by
  rw [run, incremental_step (body := mappedType) on rfl]
  exact eval_mappedType

theorem mappedPrefix_progress {modifier : Option Node} {q : Nat} {first : Derivation}
    {bracket : Token} (openHit : mappedOpening src ctx pos = some left)
    (front : optReply left.span.stop (run grammar src d .readonly_modifier ctx left.span.stop) =
      .hit modifier q first)
    (hs : scan src q .normal ctx.mode = .ok bracket) (hk : bracket.kind = .leftBracket) :
    pos < bracket.span.stop ∧ bracket.span.stop ≤ src.length := by
  have opened := mappedOpening_progress openHit
  have step := scan_progress hs (by rw [hk]; decide)
  have cursor : left.span.stop ≤ q := by
    cases hm : run grammar src d .readonly_modifier ctx left.span.stop with
    | fail why =>
      rw [hm] at front
      cases why <;> cases front
      exact Nat.le_refl _
    | hit n stop tr =>
      rw [hm] at front
      cases front
      exact Nat.le_of_lt (Ranks.run_progress grammar_checked (r := .readonly_modifier) rfl opened.2 hm).1
  exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le opened.1 cursor) step.1, step.2⟩

end Spec.TypeScript.Full
