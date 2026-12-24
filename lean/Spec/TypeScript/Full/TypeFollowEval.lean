import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Rules.TypeProbe

namespace Spec.TypeScript.Full

open Initial

def startsExpressionAt (src : Read.Input) (ctx : Context) (t : Token) : Bool :=
  expressionLead ctx t.kind || (t.kind == .kwImport &&
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | .error _ => false
    | .ok next => next.kind == .leftParen || next.kind == .less || next.kind == .dot)

def typeFollowLabel (src : Read.Input) (ctx : Context) (t : Token) : Option String :=
  if excludesTypeArguments t.kind then none
  else if t.kind == .leftParen then some "call"
  else if t.kind == .templateHead || t.kind == .noSubstitutionTemplateLiteral then some "template"
  else if t.precedingLineBreak then some "line_break"
  else if binaryLead ctx t.kind then some "binary"
  else if startsExpressionAt src ctx t then none
  else some "boundary"

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

theorem expressionStart_result {r : Rule} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (expressionStart (r := r)) =
      if startsExpressionAt src ctx t then .hit () pos {} else .fail .miss := by
  cases he : expressionLead ctx t.kind with
  | true => simp [startsExpressionAt, expressionStart, Doc.eval, hs, he]
  | false =>
    by_cases hi : t.kind = .kwImport
    · rw [hi] at he
      cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => simp [startsExpressionAt, expressionStart, tok, Doc.eval, hs, hi, he, hn]; rfl
      | ok next =>
        cases hk : next.kind == .leftParen || next.kind == .less || next.kind == .dot <;>
          simp [startsExpressionAt, expressionStart, tok, Doc.eval, hs, hi, he, hn, hk] <;> rfl
    · simp [startsExpressionAt, expressionStart, tok, Doc.eval, hs, hi, he]
      rfl

theorem canFollowTypeArguments_error {e : Diagnostic}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .error e) :
    Doc.eval src.entry src.bytes call ctx pos canFollowTypeArguments = .fail (.lexical e) := by
  simp only [canFollowTypeArguments, followsTypeList, Doc.eval, hs]
  rfl

private theorem follow_enabled (label : Alternative .type_arguments_in_expression)
    (ctx : Context) : enabled _ label ctx = true := by
  have both : ∀ a ∈ Rule.type_arguments_in_expression.alts, a.modes = .both := by decide +kernel
  obtain ⟨entry, hm, he⟩ := List.mem_map.mp label.property
  exact List.any_eq_true.mpr ⟨entry, hm, by simp [he, both _ hm]⟩

theorem canFollowTypeArguments_result (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos canFollowTypeArguments =
      match typeFollowLabel src ctx t with
      | none => .fail .miss
      | some label => .hit t pos ⟨[], [⟨.type_arguments_in_expression, label, pos, pos⟩]⟩ := by
  simp only [canFollowTypeArguments, followsTypeList, Doc.eval_negative, expressionStart_result hs,
    Doc.eval, hs, typeFollowLabel, follow_enabled, ↓reduceIte]
  by_cases hc : (t.kind == .leftParen) = true
  · simp only [hc, ↓reduceIte]
    cases excludesTypeArguments t.kind <;> rfl
  simp only [ite_eq_right hc]
  by_cases ht : (t.kind == .templateHead || t.kind == .noSubstitutionTemplateLiteral) = true
  · simp only [ht, ↓reduceIte]
    cases excludesTypeArguments t.kind <;> rfl
  simp only [ite_eq_right ht]
  by_cases hl : t.precedingLineBreak = true
  · simp only [hl, ↓reduceIte]
    cases excludesTypeArguments t.kind <;> rfl
  simp only [ite_eq_right hl]
  by_cases hb : binaryLead ctx t.kind = true
  · simp only [hb, ↓reduceIte]
    cases excludesTypeArguments t.kind <;> rfl
  simp only [ite_eq_right hb]
  by_cases he : startsExpressionAt src ctx t = true <;>
    simp only [he, Bool.false_eq_true, ↓reduceIte, negativeReply] <;>
      cases excludesTypeArguments t.kind <;> rfl

theorem canFollowTypeArguments_excluded (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hv : excludesTypeArguments t.kind = true) :
    Doc.eval src.entry src.bytes call ctx pos canFollowTypeArguments = .fail .miss := by
  rw [canFollowTypeArguments_result hs]
  simp [typeFollowLabel, hv]

end Spec.TypeScript.Full
