import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {tr : Derivation}

theorem groupedTypeStart_hit {src : Read.Input} {r : Rule}
    (hit : Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := r)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [groupedTypeStart, Doc.eval] at hit
  split at hit <;> grind

theorem typeArgumentStart_result {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos typeArgumentStart =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error d => .fail (.lexical d)
      | .ok first =>
        if first.kind = .leftParen then Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .type_argument))
        else if first.kind = .comma then .fail (.syntaxError first.span.start)
        else if typeArgumentLead ctx first.kind ||
            (first.kind == .minus && numberAhead src.bytes
              (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop)) then .hit () pos {}
        else .fail .miss := by
  rw [typeArgumentStart, typeStart, Doc.eval_choice]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [groupedTypeStart, tok, Doc.eval, hs, Failure.speculate, choiceReply]
  | ok first =>
    by_cases hp : first.kind = .leftParen
    · have hlead : typeArgumentLead ctx .leftParen = false := by
        simp [typeArgumentLead, show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
      simp [hp, Doc.eval, hs, hlead, signedTypeStart, tok, Failure.speculate]
      cases Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .type_argument)) with
      | fail reason => cases reason <;> rfl
      | hit => rfl
    have hg : Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .type_argument)) = .fail .miss := by
      simp [groupedTypeStart, Doc.eval, tok, hs, hp, Failure.speculate]
    simp only [hg, choiceReply, ite_eq_right hp]
    by_cases hc : first.kind = .comma
    · simp [Doc.eval, hs, hc]
    by_cases hm : first.kind = .minus
    · cases hn : numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop) <;>
        cases hl : typeArgumentLead ctx .minus <;>
          simp [signedTypeStart, Doc.eval, tok, hs, hm, hn, hl] <;> rfl
    cases hl : typeArgumentLead ctx first.kind <;>
      simp [signedTypeStart, Doc.eval, tok, hs, hc, hm, hl] <;> rfl

theorem typeArgument_hit {src : Read.Input} {n : Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos typeArgument = .hit n stop tr) :
    ∃ first inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first ∧ first.kind ≠ .comma ∧
      (if first.kind = .leftParen then
        Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .type_argument)) = .hit () pos {}
      else typeArgumentLead ctx first.kind = true ∨
        first.kind = .minus ∧ numberAhead src.bytes
          (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop) = true) ∧
      call .type ctx pos = .hit n stop inner ∧
      tr = { inner with marks := ⟨.type_argument, "type", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, _, inner, ha, hc, rfl⟩ := Doc.eval_seq_hit.mp h
  rw [typeArgumentStart_result (src := src)] at ha
  split at ha
  · contradiction
  next first hs =>
    split at ha
    next hp =>
      obtain ⟨rfl, rfl⟩ := groupedTypeStart_hit (src := src) ha
      exact ⟨first, inner, hs, by simp [hp], by rw [ite_eq_left hp]; exact ha, hc, rfl⟩
    next hp =>
      split at ha
      · contradiction
      next hne =>
        split at ha
        next hl => cases ha; exact ⟨first, inner, hs, hne, by simpa [hp] using hl, hc, rfl⟩
        · contradiction

theorem missingTypeArgument_result {src : Read.Input} {r : Rule} :
    Doc.eval src.entry src.bytes call ctx pos (missingTypeArgument (r := r)) =
      if ctx.flags.typeProbe then
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
        | .error d => .fail (.lexical d)
        | .ok first =>
          if first.kind = .comma then
            let name := Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)
            .hit (Node.reference ctx name none pos) pos {}
          else .fail .miss
      else .fail .miss := by
  unfold missingTypeArgument missingTypeAt
  cases hp : ctx.flags.typeProbe with
  | false => simp [Doc.eval, hp]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [nextKind, Doc.eval, hp, hs]
    | ok first =>
      by_cases hk : first.kind = .comma <;>
        simp [nextKind, Doc.eval, hp, hs, hk, Derivation.append]

theorem typeListItem_strict {src : Read.Input} {r : Rule} (noProbe : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos (typeListItem (r := r)) = call .type_argument ctx pos := by
  simp [typeListItem, missingTypeArgument_result (src := src), Doc.eval_choice, Doc.eval_ref, noProbe, choiceReply]

theorem typeItems_strict {src : Read.Input} {r : Rule} (noProbe : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos (.commaItems (r := r) typeListItem true true) =
      Doc.eval src.entry src.bytes call ctx pos (.commaItems (r := r) (.ref .type_argument) true true) := by
  simp only [Doc.eval_commaItems, Form.separated1, Doc.eval_map, Doc.eval_seq, Doc.eval_many,
    typeListItem_strict (src := src) noProbe, Doc.eval_ref]

private theorem angle_hit {src : Read.Input} {r : Rule} {kind : TokenKind}
    (hit : Doc.eval (owner := r) src.entry src.bytes call ctx pos (.tok .typeDelimiter kind) =
      .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [Doc.eval] at hit
  split at hit <;> grind

theorem typeArgumentClose_hit {src : Read.Input} {r : Rule}
    (hit : Doc.eval src.entry src.bytes call ctx pos (typeArgumentClose (r := r)) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok t ∧ t.kind = .greater ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  obtain ⟨⟨_, right⟩, hclose, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, htok, rfl⟩ := Doc.eval_seq_hit.mp hclose
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hv).1
  exact angle_hit (src := src) htok

theorem typeArgumentClose_error {r : Rule} (hs : scan src pos .typeDelimiter ctx.mode = .ok t)
    (hk : t.kind ≠ .greater) :
    eval src call ctx pos (typeArgumentClose (r := r)) = .fail (.syntaxError t.span.start) := by
  simp [typeArgumentClose, eval, hs, hk]

theorem typeClose_strict {src : Read.Input} {r : Rule} {kind : TokenKind} {right : Body r Token}
    (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos (typeClose kind right) = Doc.eval src.entry src.bytes call ctx pos right := by
  simp [typeClose, Doc.eval, strict]

theorem typeClose_match {src : Read.Input} {r : Rule} {right : Body r Token} (kind : TokenKind)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok t) (hk : t.kind = kind) :
    Doc.eval src.entry src.bytes call ctx pos (typeClose kind right) = Doc.eval src.entry src.bytes call ctx pos right := by
  cases hp : ctx.flags.typeProbe <;> simp [typeClose, Doc.eval, hp, hs, hk]

theorem typeClose_missing {src : Read.Input} {r : Rule} {right : Body r Token} (kind : TokenKind)
    (probe : ctx.flags.typeProbe = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok t) (hk : t.kind ≠ kind) :
    Doc.eval src.entry src.bytes call ctx pos (typeClose kind right) =
      .hit ⟨kind, ⟨pos, pos⟩, [], .typeDelimiter, .plain⟩ pos {} := by
  simp [typeClose, Doc.eval, probe, hs, hk, Derivation.append]

theorem typeClose_probe_error {src : Read.Input} {r : Rule} {right : Body r Token} {d : Diagnostic}
    (kind : TokenKind) (probe : ctx.flags.typeProbe = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .error d) :
    Doc.eval src.entry src.bytes call ctx pos (typeClose kind right) = .fail (.lexical d) := by
  simp [typeClose, Doc.eval, probe, hs]

theorem typeArguments_hit {src : Read.Input} {args : Delimited} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos typeArguments = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok left ∧ left.kind = .less ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes args.items.span.stop .typeDelimiter = .ok right ∧ right.kind = .greater ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop
        (.commaItems (r := .type_arguments) typeListItem true true) =
        .hit args.items args.items.span.stop inner ∧
      (args.items.values = [] → args.items.span.stop = left.span.stop ∧
        args.items.trailingComma = false ∧ inner = {}) ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.type_arguments, "list", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := angle_hit (src := src) hl
  rw [typeClose_strict (src := src) strict] at hr
  obtain ⟨ht, hu, rfl, rfl⟩ := typeArgumentClose_hit (src := src) hr
  obtain ⟨hm, empty⟩ := Doc.commaItems_span hi
  refine ⟨?_, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, ?_, congrArg Span.start hm,
    by simpa [hm] using hi, ?_, by simp [Derivation.append]⟩
  all_goals simp [Enclosed.span, hm]
  exact fun h => (empty h).2

end Spec.TypeScript.Full
