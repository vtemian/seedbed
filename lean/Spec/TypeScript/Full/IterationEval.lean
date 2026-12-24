import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {node : Node}

theorem forBinding_hit (hit : eval src call ctx pos forBinding = .hit node stop tr) :
    ∃ decls inner, eval src call ctx pos (.look forDeclarationLead) = .hit () pos {} ∧
      call .declaration_list (ctx.enter .disallowIn) pos = .hit decls stop inner ∧
      node = restoreListFlags ctx decls ∧
      node.flags = { decls.flags with disallowIn := !ctx.flags.allowIn } ∧
      tr = { inner with marks := ⟨.for_binding, "declaration", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨⟨⟩, decls⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨start, front, inner, hl, hd, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨rfl, rfl⟩ : start = pos ∧ front = {} := by
    rw [eval_look] at hl
    cases h : eval src call ctx pos forDeclarationLead with
    | fail => simp [h, lookReply] at hl
    | hit =>
      rw [h] at hl
      cases hl
      exact ⟨rfl, rfl⟩
  refine ⟨decls, inner, hl, eval_cut_hit.mp hd, rfl, ?_, ?_⟩
  · cases decls; rfl
  · simp [Derivation.append]

theorem forHead_hit {src : Read.Input} {h : ForHead} (hit : Doc.eval src.entry src.bytes call ctx pos forHead = .hit h stop tr) :
    h.valid = true ∧ Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok h.keyword ∧ h.keyword.kind = .kwFor ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok h.boundary ∧
      ∃ q left inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok left ∧ left.kind = .leftParen ∧
        optReply left.span.stop (call .for_init ctx left.span.stop) = .hit h.initial stop inner := by
  obtain ⟨_, _, hv, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨hm, valid⟩ := Doc.eval_validate_hit.mp hv
  obtain ⟨⟨kw, aw, left, init, t⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hk, ha, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, _, _⟩ := Read.normalToken_hit (Doc.eval_validate_hit.mp hk).1
  obtain ⟨q, _, _, _, hr, _⟩ := Doc.eval_seq_hit.mp ha
  obtain ⟨_, _, _, hl, hi, _⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨ls, lk, rfl, _⟩ := requiredRight_hit hl
  obtain ⟨_, inner, _, initHit, peek, _⟩ := Doc.eval_seq_hit.mp hi
  obtain ⟨boundary, rfl, _⟩ := Doc.peek_hit_iff.mp peek
  rw [Doc.eval_opt, Doc.eval_ref] at initHit
  refine ⟨?_, hs, kind, boundary, q, left, inner, ls, lk, initHit⟩
  dsimp only at valid
  split at valid
  · assumption
  · contradiction

theorem forKind_boundary {awaited : Bool} {token : TokenKind} {kind : Kind}
    (selected : forKind awaited token = some kind) :
    (token = .semicolon ∧ kind = .forStatement ∧ awaited = false) ∨
    (token = .kwIn ∧ kind = .forInStatement ∧ awaited = false) ∨
    (token = .kwOf ∧ kind = .forOfStatement) := by
  unfold forKind at selected
  split at selected <;> cases awaited <;> cases selected <;> simp_all

private theorem forKind_select {awaited : Bool} {token : TokenKind} {kind : Kind}
    (selected : forKind awaited token = some kind) :
    ((kind = .forInStatement ∨ kind = .forOfStatement) → token ≠ .semicolon) ∧
      (awaited = true → token = .kwOf ∧ kind = .forOfStatement) := by
  rcases forKind_boundary selected with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem forGuard_hit {src : Read.Input} {α : Type} {a : Body .for_statement α} {x : α} {p : Context → α → Bool}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.guard p a) = .hit x stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit x stop tr ∧ p ctx x = true := by
  rw [Doc.eval] at hit
  split at hit
  · contradiction
  next y q first hy =>
    split at hit
    next hp => cases hit; exact ⟨hy, hp⟩
    · contradiction

theorem forStatement_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos forStatement = .hit node stop tr) :
    ∃ h tail body q first rest,
      Doc.eval src.entry src.bytes call ctx pos forHead = .hit h q first ∧
      Doc.eval src.entry src.bytes call ctx q forTail = .hit (tail, body) stop rest ∧ tr = first.append rest ∧
      node = h.build ctx tail body ∧ node.kind = tail.kind ∧
      forKind h.awaited.isSome h.boundary.kind = some node.kind ∧
      ((node.kind = .forInStatement ∨ node.kind = .forOfStatement) → h.initial.isSome = true) ∧
      (h.awaited.isSome = true → h.boundary.kind = .kwOf ∧ node.kind = .forOfStatement) := by
  obtain ⟨⟨h, tail, body⟩, hg, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨hp, allowed⟩ := forGuard_hit hg
  obtain ⟨q, first, rest, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  have selected : forKind h.awaited.isSome h.boundary.kind = some tail.kind := beq_iff_eq.mp allowed
  have kind : (h.build ctx tail body).kind = tail.kind := by cases tail <;> rfl
  obtain ⟨other, awaited⟩ := forKind_select selected
  refine ⟨h, tail, body, q, first, rest, hh, ht, rfl, rfl, kind, ?_⟩
  rw [kind]
  refine ⟨selected, ?_, awaited⟩
  intro branch
  have valid := (forHead_hit hh).1
  simp [ForHead.valid, other branch] at valid
  exact valid.1

end Spec.TypeScript.Full
