import Proofs.TypeScript.Parser.FullNamesObject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {src : Source} {t : Table} {table : full.Table} {span : Span} {flags : Full.Flags}

private theorem ambient_complete (v : Full.Node) :
    (Full.ambientModifier v).completeNames = v.completeNames := by
  cases v
  rw [Full.ambientModifier, Full.Node.completeNames_mk, Full.Node.completeNames_mk]

theorem classNamed_complete (ms : Initial.Items Full.Node) :
    (Full.classNamedModifiers ms).values.all Full.Node.completeNames =
      ms.values.all Full.Node.completeNames := by
  unfold Full.classNamedModifiers
  split
  · simp [List.all_map, Function.comp_def, ambient_complete]
  · rfl

theorem Valid.classConstructor (h : Valid t table) {body : ObjectBody}
    {fs : Full.Fields Full.Node Full.Kind.«constructor».layout}
    (hd : resolveConstructor src table body = some fs) :
    let s := combined (readOptionalItems t body.types)
      (combined (readItems t body.parameters)
      (combined (readOptional t body.result) (readOptional t body.body)))
    Matches t.base.val ⟨s, s⟩ (.mk span .«constructor» fs flags) := by
  obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hv, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children] using! (h.optionalItems ht).combine
    ((h.items hp).combine ((h.optional hr).combine (h.optional hv)))

private theorem field_question (ctx : Context) (span : Option text.Span) :
    (objectQuestion ctx span).toList.all Full.Node.completeNames = true := by
  cases span <;> simp [objectQuestion]
  erw [Full.Node.completeNames_mk]
  rfl

theorem Valid.classField (h : Valid t table) {ctx : Context} {key : NodeId}
    {question : Option text.Span} {bang ty init : Option NodeId}
    {fs : Full.Fields Full.Node Full.Kind.propertyDeclaration.layout}
    (hd : resolveClassField table ctx key question bang ty init = some fs) :
    let s := combined (lookup t key).all (combined (readOptional t bang)
      (combined (readOptional t ty) (readOptional t init)))
    Matches t.base.val ⟨s, s⟩ (.mk span .propertyDeclaration fs flags) := by
  obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hi, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, field_question] using!
    (h.child hk).combine ((h.optional hb).combine ((h.optional ht).combine (h.optional hi)))

end seedbed_typescript.parser.full.names
