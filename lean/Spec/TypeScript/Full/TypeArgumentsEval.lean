import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {tr : Derivation}

theorem groupedTypeStart_hit {r : Rule}
    (hit : eval src call ctx pos (groupedTypeStart (r := r)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [groupedTypeStart, eval] at hit
  split at hit <;> grind

theorem typeArgumentStart_result :
    eval src call ctx pos typeArgumentStart =
      match scan src pos .normal ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok first =>
        if first.kind = .leftParen then eval src call ctx pos (groupedTypeStart (r := .type_argument))
        else if first.kind = .comma then .fail (.syntaxError first.span.start)
        else if typeArgumentLead ctx first.kind ||
            (first.kind == .minus && numberAhead src first.span.stop) then .hit () pos {}
        else .fail .miss := by
  rw [typeArgumentStart, typeStart, eval_choice]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [groupedTypeStart, tok, eval, hs, Failure.speculate, choiceReply]
  | ok first =>
    by_cases hp : first.kind = .leftParen
    · have hlead : typeArgumentLead ctx .leftParen = false := by
        simp [typeArgumentLead, show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
      simp [hp, eval, hs, hlead, signedTypeStart, tok, Failure.speculate]
      cases eval src call ctx pos (groupedTypeStart (r := .type_argument)) with
      | fail reason => cases reason <;> rfl
      | hit => rfl
    have hg : eval src call ctx pos (groupedTypeStart (r := .type_argument)) = .fail .miss := by
      simp [groupedTypeStart, eval, tok, hs, hp, Failure.speculate]
    simp only [hg, choiceReply, ite_eq_right hp]
    by_cases hc : first.kind = .comma
    · simp [eval, hs, hc]
    by_cases hm : first.kind = .minus
    · cases hn : numberAhead src first.span.stop <;> cases hl : typeArgumentLead ctx .minus <;>
        simp [signedTypeStart, eval, tok, hs, hm, hn, hl] <;> rfl
    cases hl : typeArgumentLead ctx first.kind <;>
      simp [signedTypeStart, eval, tok, hs, hc, hm, hl] <;> rfl

theorem typeArgument_hit {n : Node}
    (hit : eval src call ctx pos typeArgument = .hit n stop tr) :
    ∃ first inner, scan src pos .normal ctx.mode = .ok first ∧ first.kind ≠ .comma ∧
      (if first.kind = .leftParen then
        eval src call ctx pos (groupedTypeStart (r := .type_argument)) = .hit () pos {}
      else typeArgumentLead ctx first.kind = true ∨
        first.kind = .minus ∧ numberAhead src first.span.stop = true) ∧
      call .type ctx pos = .hit n stop inner ∧
      tr = { inner with marks := ⟨.type_argument, "type", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨_, _⟩, h, rfl⟩ := eval_map_hit.mp h
  obtain ⟨_, _, inner, ha, hc, rfl⟩ := eval_seq_hit.mp h
  rw [typeArgumentStart_result] at ha
  split at ha
  · contradiction
  next first hs =>
    split at ha
    next hp =>
      obtain ⟨rfl, rfl⟩ := groupedTypeStart_hit ha
      exact ⟨first, inner, hs, by simp [hp], by rw [ite_eq_left hp]; exact ha, hc, rfl⟩
    next hp =>
      split at ha
      · contradiction
      next hne =>
        split at ha
        next hl => cases ha; exact ⟨first, inner, hs, hne, by simpa [hp] using hl, hc, rfl⟩
        · contradiction

theorem missingTypeArgument_result {r : Rule} :
    eval src call ctx pos (missingTypeArgument (r := r)) =
      if ctx.flags.typeProbe then
        match scan src pos .normal ctx.mode with
        | .error d => .fail (.lexical d)
        | .ok first =>
          if first.kind = .comma then
            let name := Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)
            .hit (Node.reference ctx name none pos) pos {}
          else .fail .miss
      else .fail .miss := by
  unfold missingTypeArgument missingTypeAt
  cases hp : ctx.flags.typeProbe with
  | false => simp [eval, hp]
  | true =>
    cases hs : scan src pos .normal ctx.mode with
    | error => simp [nextKind, eval, hp, hs]
    | ok first =>
      by_cases hk : first.kind = .comma <;>
        simp [nextKind, eval, hp, hs, hk, Derivation.append]

theorem typeListItem_strict {r : Rule} (noProbe : ctx.flags.typeProbe = false) :
    eval src call ctx pos (typeListItem (r := r)) = call .type_argument ctx pos := by
  simp [typeListItem, missingTypeArgument_result, eval_choice, eval_ref, noProbe, choiceReply]

theorem typeItems_strict {r : Rule} (noProbe : ctx.flags.typeProbe = false) :
    eval src call ctx pos (.commaItems (r := r) typeListItem true true) =
      eval src call ctx pos (.commaItems (r := r) (.ref .type_argument) true true) := by
  simp only [eval_commaItems, Form.separated1, eval_map, eval_seq, eval_many,
    typeListItem_strict noProbe, eval_ref]

private theorem angle_hit {r : Rule} {kind : TokenKind}
    (hit : eval (owner := r) src call ctx pos (.tok .typeDelimiter kind) =
      .hit t stop tr) :
    scan src pos .typeDelimiter ctx.mode = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [eval] at hit
  split at hit <;> grind

theorem typeArgumentClose_hit {r : Rule}
    (hit : eval src call ctx pos (typeArgumentClose (r := r)) = .hit t stop tr) :
    scan src pos .typeDelimiter ctx.mode = .ok t ∧ t.kind = .greater ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  obtain ⟨⟨_, right⟩, hclose, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, htok, rfl⟩ := eval_seq_hit.mp hclose
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hv).1
  exact angle_hit htok

theorem typeArgumentClose_error {r : Rule} (hs : scan src pos .typeDelimiter ctx.mode = .ok t)
    (hk : t.kind ≠ .greater) :
    eval src call ctx pos (typeArgumentClose (r := r)) = .fail (.syntaxError t.span.start) := by
  simp [typeArgumentClose, eval, hs, hk]

theorem typeClose_strict {r : Rule} {kind : TokenKind} {right : Body r Token}
    (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos (typeClose kind right) = eval src call ctx pos right := by
  simp [typeClose, eval, strict]

theorem typeClose_match {r : Rule} {right : Body r Token} (kind : TokenKind)
    (hs : scan src pos .typeDelimiter ctx.mode = .ok t) (hk : t.kind = kind) :
    eval src call ctx pos (typeClose kind right) = eval src call ctx pos right := by
  cases hp : ctx.flags.typeProbe <;> simp [typeClose, eval, hp, hs, hk]

theorem typeClose_missing {r : Rule} {right : Body r Token} (kind : TokenKind)
    (probe : ctx.flags.typeProbe = true)
    (hs : scan src pos .typeDelimiter ctx.mode = .ok t) (hk : t.kind ≠ kind) :
    eval src call ctx pos (typeClose kind right) =
      .hit ⟨kind, ⟨pos, pos⟩, [], .typeDelimiter, .plain⟩ pos {} := by
  simp [typeClose, eval, probe, hs, hk, Derivation.append]

theorem typeClose_probe_error {r : Rule} {right : Body r Token} {d : Diagnostic}
    (kind : TokenKind) (probe : ctx.flags.typeProbe = true)
    (hs : scan src pos .typeDelimiter ctx.mode = .error d) :
    eval src call ctx pos (typeClose kind right) = .fail (.lexical d) := by
  simp [typeClose, eval, probe, hs]

theorem typeArguments_hit {args : Delimited} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos typeArguments = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      scan src pos .typeDelimiter ctx.mode = .ok left ∧ left.kind = .less ∧
      scan src args.items.span.stop .typeDelimiter ctx.mode = .ok right ∧ right.kind = .greater ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      eval src call ctx left.span.stop
        (.commaItems (r := .type_arguments) typeListItem true true) =
        .hit args.items args.items.span.stop inner ∧
      (args.items.values = [] → args.items.span.stop = left.span.stop ∧
        args.items.trailingComma = false ∧ inner = {}) ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.type_arguments, "list", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := angle_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨ht, hu, rfl, rfl⟩ := typeArgumentClose_hit hr
  obtain ⟨hm, empty⟩ := commaItems_span hi
  refine ⟨?_, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, ?_, congrArg Span.start hm,
    by simpa [hm] using hi, ?_, by simp [Derivation.append]⟩
  all_goals simp [Enclosed.span, hm]
  exact fun h => (empty h).2

end Spec.TypeScript.Full
