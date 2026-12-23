import Proofs.TypeScript.Parser.FullNamesBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {src : Source} {t : Table} {table : full.Table} {span : Span} {flags : Full.Flags}
  {ctx : Context} {mods : Option Items} {field : ObjectField}

private theorem objectQuestion_complete (ctx : Context) (span : Option text.Span) :
    (objectQuestion ctx span).toList.all Full.Node.completeNames = true := by
  cases span <;> simp [objectQuestion]
  erw [Full.Node.completeNames_mk]
  rfl

private theorem objectBang_complete (ctx : Context) (span : Option text.Span) :
    (objectBang ctx span).toList.all Full.Node.completeNames = true := by
  cases span <;> simp [objectBang]
  erw [Full.Node.completeNames_mk]
  rfl

private theorem objectEqual_complete (ctx : Context) (span : Option text.Span) :
    (objectEqual ctx span).toList.all Full.Node.completeNames = true := by
  cases span <;> simp [objectEqual]
  erw [Full.Node.completeNames_mk]
  rfl

private theorem functionStar_complete (ctx : Context) (span : Option text.Span) :
    (functionStar ctx span).toList.all Full.Node.completeNames = true := by
  cases span <;> simp [functionStar]
  erw [Full.Node.completeNames_mk]
  rfl

theorem Valid.objectValue (h : Valid t table) {v : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.propertyAssignment.layout}
    (hd : resolveObjectValue src table ctx mods field v = some fs) :
    let s := combined (readOptionalItems t mods)
      (combined (lookup t field.name).all (lookup t v).all)
    Matches t.base.val ⟨s, s⟩ (.mk span .propertyAssignment fs flags) := by
  obtain ⟨_, hm, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hv, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, objectQuestion_complete, objectBang_complete] using!
      (h.optionalItems hm).combine ((h.child hk).combine (h.child hv))

theorem Valid.shortValue (h : Valid t table) {e : Option text.Span} {v : Option NodeId}
    {fs : Full.Fields Full.Node Full.Kind.shorthandPropertyAssignment.layout}
    (hd : resolveShortValue src table ctx mods field e v = some fs) :
    let s := combined (readOptionalItems t mods)
      (combined (lookup t field.name).all (readOptional t v))
    Matches t.base.val ⟨s, s⟩ (.mk span .shorthandPropertyAssignment fs flags) := by
  obtain ⟨_, hm, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hv, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, objectQuestion_complete, objectBang_complete, objectEqual_complete] using!
      (h.optionalItems hm).combine ((h.child hk).combine (h.optional hv))

theorem Valid.objectMethod (h : Valid t table) {star : Option text.Span} {tail : ObjectBody}
    {fs : Full.Fields Full.Node Full.Kind.methodDeclaration.layout}
    (hd : resolveObjectMethod src table ctx mods star field tail = some fs) :
    let s := combined (readOptionalItems t mods)
      (combined (lookup t field.name).all (combined (readOptionalItems t tail.types)
      (combined (readItems t tail.parameters)
      (combined (readOptional t tail.result) (readOptional t tail.body)))))
    Matches t.base.val ⟨s, s⟩ (.mk span .methodDeclaration fs flags) := by
  obtain ⟨_, hm, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hv, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, objectQuestion_complete, objectBang_complete, functionStar_complete] using!
      (h.optionalItems hm).combine ((h.child hk).combine ((h.optionalItems ht).combine
        ((h.items hp).combine ((h.optional hr).combine (h.optional hv)))))

end seedbed_typescript.parser.full.names
