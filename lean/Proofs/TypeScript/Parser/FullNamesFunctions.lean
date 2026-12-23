import Proofs.TypeScript.Parser.FullNamesBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {src : Source} {t : Table} {table : full.Table} {span : Span} {flags : Full.Flags}

private theorem star_complete (ctx : Context) (star : Option text.Span) :
    (functionStar ctx star).toList.all Full.Node.completeNames = true := by
  cases star <;> simp [functionStar]
  erw [Full.Node.completeNames_mk]
  rfl

private theorem async_complete (s : text.Span) (ctx : Context) :
    (Full.Node.mk (specSpan s) .asyncKeyword .nil (fullFlags ctx)).completeNames = true := by
  erw [Full.Node.completeNames_mk]
  rfl

theorem Valid.functionDeclaration (h : Valid t table) {ctx : Context}
    {fields : FunctionFields} {body : Option NodeId}
    {fs : Full.Fields Full.Node Full.Kind.functionDeclaration.layout}
    (hd : resolveFunctionDeclaration src table ctx fields body = some fs) :
    let s := combined (readOptional t fields.name)
      (combined (readOptionalItems t fields.types)
      (combined (readItems t fields.parameters)
      (combined (readOptional t fields.result) (readOptional t body))))
    Matches t.base.val ⟨s, s⟩ (.mk span .functionDeclaration fs flags) := by
  obtain ⟨_, hn, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hb, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, star_complete] using!
      (h.optional hn).combine
        ((h.optionalItems ht).combine
        ((h.items hp).combine
        ((h.optional hr).combine (h.optional hb))))

theorem Valid.functionExpression (h : Valid t table) {ctx : Context}
    {pos : Usize} {modifier : Option text.Span} {fields : FunctionFields} {body : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.functionExpression.layout}
    (hd : resolveFunctionExpression src table ctx pos modifier fields body = some fs) :
    let s := combined (readOptional t fields.name)
      (combined (readOptionalItems t fields.types)
      (combined (readItems t fields.parameters)
      (combined (readOptional t fields.result) (lookup t body).all)))
    Matches t.base.val ⟨s, s⟩ (.mk span .functionExpression fs flags) := by
  obtain ⟨_, hn, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hb, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  cases modifier <;>
    simpa [Full.Fields.children, star_complete, functionModifiers, async_complete] using!
      (h.optional hn).combine
        ((h.optionalItems ht).combine
        ((h.items hp).combine
        ((h.optional hr).combine (h.child hb))))

end seedbed_typescript.parser.full.names
