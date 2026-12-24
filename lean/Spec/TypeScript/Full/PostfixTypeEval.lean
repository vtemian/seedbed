import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.UpdateEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {t : Token} {b : TypeBracket} {xs : List TypeSuffix}

theorem TypeBracket.build_span (ctx : Context) (head : Node) (b : TypeBracket) :
    (b.build ctx head).span = ⟨head.span.start, b.stop⟩ := by
  obtain ⟨index, _⟩ := b
  cases index <;> rfl

theorem TypeBracket.build_children (ctx : Context) (head : Node) (b : TypeBracket) :
    (b.build ctx head).children = head :: b.index.toList := by
  obtain ⟨index, _⟩ := b
  cases index <;> rfl

theorem TypeBracket.spans (ctx : Context) (head : Node) (xs : List TypeBracket) :
    (xs.scanl (TypeBracket.build ctx) head).map Node.span =
      head.span :: xs.map (fun b => ⟨head.span.start, b.stop⟩) := by
  induction xs generalizing head with
  | nil => simp
  | cons b rest ih =>
    rw [List.scanl_cons, List.map_cons, ih, List.map_cons, TypeBracket.build_span]

theorem TypeSuffix.build_span (ctx : Context) (head : Node) (s : TypeSuffix) :
    (s.build ctx head).span = ⟨head.span.start, s.stop⟩ := by
  cases s with
  | bracket b => exact TypeBracket.build_span ctx head b
  | nullable | nonNullable => rfl

theorem TypeSuffix.build_children (ctx : Context) (head : Node) (s : TypeSuffix) :
    (s.build ctx head).children = match s with
      | .bracket b => head :: b.index.toList
      | _ => [head] := by
  cases s with
  | bracket b => exact TypeBracket.build_children ctx head b
  | nullable | nonNullable => rfl

theorem TypeSuffix.spans (ctx : Context) (head : Node) (xs : List TypeSuffix) :
    (xs.scanl (TypeSuffix.build ctx) head).map Node.span =
      head.span :: xs.map (fun s => ⟨head.span.start, s.stop⟩) := by
  induction xs generalizing head with
  | nil => simp
  | cons s rest ih =>
    rw [List.scanl_cons, List.map_cons, ih, List.map_cons, TypeSuffix.build_span]

theorem postfixTypeTail_lineBreak {src : Read.Input} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos postfixTypeTail = .fail .miss := by
  simp only [postfixTypeTail, typeBracketTail, indexedTypeTail, arrayTypeTail, nonNullableTail,
    nullableTail, postfixToken_lineBreak (src := src) _ hs hb, Doc.eval]
  rfl

theorem postfixTypeTail_bang {src : Read.Input} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .bang) (hb : t.precedingLineBreak = false) :
    Doc.eval src.entry src.bytes call ctx pos postfixTypeTail = .hit (.nonNullable t.span.stop) t.span.stop
      ⟨[t], [⟨.postfix_type, "non_nullable", pos, t.span.stop⟩]⟩ := by
  simp [postfixTypeTail, typeBracketTail, indexedTypeTail, arrayTypeTail, nonNullableTail,
    postfixToken, tok, Doc.eval, hs, hk, hb]
  rfl

theorem postfixTypeTail_question {src : Read.Input} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .question) (hb : t.precedingLineBreak = false) :
    Doc.eval src.entry src.bytes call ctx pos postfixTypeTail =
      match Doc.eval src.entry src.bytes call ctx t.span.stop (typeAhead (r := .postfix_type)) with
      | .hit .. => .fail .miss
      | .fail reason =>
        if reason.speculate = .miss then .hit (.nullable t.span.stop) t.span.stop
          ⟨[t], [⟨.postfix_type, "nullable", pos, t.span.stop⟩]⟩
        else .fail reason := by
  simp [postfixTypeTail, typeBracketTail, indexedTypeTail, arrayTypeTail, nonNullableTail,
    nullableTail, postfixToken, tok, Doc.eval, hs, hk, hb, Doc.eval_negative]
  cases Doc.eval src.entry src.bytes call ctx t.span.stop (typeAhead (r := .postfix_type)) with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem typeStart_hit {src : Read.Input} {r : Rule}
    (hit : Doc.eval src.entry src.bytes call ctx pos (typeStart (r := r) (.peek .normal)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  unfold typeStart groupedTypeStart signedTypeStart at hit
  rw [Doc.eval] at hit
  split at hit
  · rw [Doc.eval] at hit
    split at hit
    · rw [Doc.eval] at hit
      split at hit <;> grind
    · obtain ⟨_, h, _⟩ := Doc.eval_map_hit.mp hit
      rw [Doc.eval, Doc.eval] at h
      split at h <;> grind
  · rw [Doc.eval] at hit
    split at hit <;> grind

theorem indexTypeStart_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos indexTypeStart = .hit () stop tr) :
    stop = pos ∧ tr = {} := typeStart_hit (src := src) hit

theorem typeAhead_hit {src : Read.Input} {r : Rule}
    (hit : Doc.eval src.entry src.bytes call ctx pos (typeAhead (r := r)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [typeAhead, Doc.eval_choice, Doc.eval_attempt] at hit
  cases h : Doc.eval src.entry src.bytes call ctx pos (typeStart (r := r) (.peek .normal)) with
  | hit v q trace =>
    simp [h, attemptReply, choiceReply] at hit
    obtain ⟨rfl, rfl⟩ := hit
    exact typeStart_hit (src := src) h
  | fail reason =>
    cases reason <;> simp [h, attemptReply, choiceReply, Failure.speculate] at hit
    all_goals
      obtain ⟨_, hg, _⟩ := Doc.eval_map_hit.mp hit
      rw [Doc.eval, Doc.eval] at hg
      split at hg <;> grind

theorem typeAhead_error {src : Read.Input} {r : Rule} {d : Diagnostic}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .error d) :
    Doc.eval src.entry src.bytes call ctx pos (typeAhead (r := r)) =
      if (malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode).any
          (· != .privateName) then .hit () pos {} else .fail .miss := by
  cases he : malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode with
  | none => simp [typeAhead, typeStart, groupedTypeStart, tok, Doc.eval, hs, he, Failure.speculate]
  | some kind =>
    cases kind <;> simp [typeAhead, typeStart, groupedTypeStart, tok, Doc.eval, hs, he, Failure.speculate]

theorem typeBracketClose_strict {src : Read.Input} (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos typeBracketClose =
      Doc.eval src.entry src.bytes call ctx pos (requiredRight (r := .postfix_type) .rightBracket) := by
  simp [typeBracketClose, typeClose, Doc.eval, strict]

theorem typeBracketTail_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos typeBracketTail = .hit b stop tr) :
    b.stop = stop ∧ ∃ left right, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧
      left.kind = .leftBracket ∧ left.precedingLineBreak = false ∧
      right.kind = .rightBracket ∧ right.span.stop = stop ∧
      match b.index with
      | none => Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok right ∧
          tr = ⟨[left, right], [⟨.postfix_type, "array", pos, stop⟩]⟩
      | some i => ∃ q inner, call .type ctx left.span.stop = .hit i q inner ∧
          Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧
          tr = ⟨left :: (inner.tokens ++ [right]),
            ⟨.postfix_type, "indexed", pos, stop⟩ :: inner.marks⟩ := by
  rw [typeBracketTail, Doc.eval] at hit
  split at hit
  · obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨left, right⟩, hp, rfl⟩ := Doc.eval_map_hit.mp h
    obtain ⟨_, _, _, hl, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨hs, hk, _, hb, rfl, rfl⟩ := (postfixToken_hit (src := src)).mp hl
    rw [typeBracketClose_strict (src := src) strict] at hr
    obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit (src := src) hr
    exact ⟨rfl, left, right, hs, hk, hb, hu, rfl, ht, rfl⟩
  · obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨left, _, i, right⟩, hp, rfl⟩ := Doc.eval_map_hit.mp h
    obtain ⟨_, _, _, hl, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨hs, hk, _, hb, rfl, rfl⟩ := (postfixToken_hit (src := src)).mp hl
    obtain ⟨_, _, _, ha, hc, rfl⟩ := Doc.eval_seq_hit.mp ht
    obtain ⟨rfl, rfl⟩ := indexTypeStart_hit (src := src) ha
    obtain ⟨q, inner, _, hi, hr, rfl⟩ := Doc.eval_seq_hit.mp hc
    rw [typeBracketClose_strict (src := src) strict] at hr
    obtain ⟨hx, hu, rfl, rfl⟩ := requiredRight_hit (src := src) hr
    exact ⟨rfl, left, right, hs, hk, hb, hu, rfl, q, inner, Doc.eval_cut_hit.mp hi, hx,
      by simp [Derivation.append]⟩

theorem postfixTypeTail_hit {src : Read.Input} {s : TypeSuffix} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos postfixTypeTail = .hit s stop tr) :
    s.stop = stop ∧ match s with
      | .bracket br => Doc.eval src.entry src.bytes call ctx pos typeBracketTail = .hit br stop tr
      | .nonNullable p => ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .bang ∧
          t.precedingLineBreak = false ∧ t.span.stop = p ∧
          tr = ⟨[t], [⟨.postfix_type, "non_nullable", pos, stop⟩]⟩
      | .nullable p => ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .question ∧
          t.precedingLineBreak = false ∧ t.span.stop = p ∧
          Doc.eval src.entry src.bytes call ctx p (.look (typeAhead (r := .postfix_type))) = .fail .miss ∧
          tr = ⟨[t], [⟨.postfix_type, "nullable", pos, stop⟩]⟩ := by
  rw [postfixTypeTail, Doc.eval] at hit
  split at hit
  · rw [Doc.eval] at hit
    split at hit
    · obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
      obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
      obtain ⟨_, _, last, ht, hn, rfl⟩ := Doc.eval_seq_hit.mp hp
      obtain ⟨hs, hk, _, hb, rfl, rfl⟩ := (postfixToken_hit (src := src)).mp ht
      have h : stop = t.span.stop ∧ last = {} := by
        rw [Doc.eval_negative] at hn
        unfold negativeReply at hn
        split at hn <;> grind
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, t, hs, hk, hb, rfl, (Doc.negative_iff _ _ _ _ _).mp hn, rfl⟩
    · obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
      obtain ⟨t, ht, rfl⟩ := Doc.eval_map_hit.mp hm
      obtain ⟨hs, hk, _, hb, rfl, rfl⟩ := (postfixToken_hit (src := src)).mp ht
      exact ⟨rfl, t, hs, hk, hb, rfl, rfl⟩
  · obtain ⟨_, h, rfl⟩ := Doc.eval_map_hit.mp hit
    exact ⟨(typeBracketTail_hit (src := src) strict h).1, h⟩

theorem postfixType_order {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (steps : Repeated (fun p => Doc.eval src.entry src.bytes call ctx p postfixTypeTail) pos xs stop tr) :
    (∀ a ∈ xs, pos < a.stop ∧ a.stop ≤ stop) ∧ xs.Pairwise (fun a b => a.stop < b.stop) := by
  induction steps with
  | stop => simp
  | @next p a q first xs last rest step lt tail ih =>
    have he := (postfixTypeTail_hit (src := src) strict step).1
    have hq := Nat.le_trans (Nat.le_add_right q _) tail.bounds
    simp only [List.pairwise_cons, List.forall_mem_cons, he]
    exact ⟨⟨⟨lt, hq⟩, fun b hb => ⟨Nat.lt_trans lt (ih.1 b hb).1, (ih.1 b hb).2⟩⟩,
      fun b hb => (ih.1 b hb).1, ih.2⟩

theorem postfixType_hit (hit : eval src call ctx pos postfixType = .hit value stop tr) :
    ∃ head q first rest last, call .primary_type ctx pos = .hit head q first ∧
      Repeated (fun p => eval src call ctx p postfixTypeTail) q rest stop last ∧
      value = rest.foldl (TypeSuffix.build ctx) head ∧
      tr = Derivation.append
        { first with marks := ⟨.postfix_type, "primary", pos, q⟩ :: first.marks } last := by
  obtain ⟨⟨head, rest⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, last, hh, ht, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, first, hc, rfl⟩ := eval_tag_hit.mp hh
  exact ⟨head, q, first, rest, last, hc, (eval_many_hit.mp ht).2, rfl, rfl⟩

end Spec.TypeScript.Full
