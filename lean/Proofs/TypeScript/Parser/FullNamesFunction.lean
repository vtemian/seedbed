import Proofs.TypeScript.Parser.FullNamesBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {src : Source} {t : Table} {table : full.Table} {span : Span} {flags : Full.Flags}

private theorem singleton_values (n : Option Full.Node) (pos : Nat) :
    (n.map (Full.arrowSingleton pos)).toList.flatMap Initial.Items.values = n.toList := by
  cases n <;> rfl

theorem Valid.conditional (h : Valid t table) {test : NodeId} {question : NodeId} {yes : NodeId}
    {colon : NodeId} {no : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.conditionalExpression.layout}
    (hd : resolveConditional table test question yes colon no = some fs) :
    let s := combined (lookup t test).all
      (combined (lookup t question).all
      (combined (lookup t yes).all
      (combined (lookup t colon).all (lookup t no).all)))
    Matches t.base.val ⟨s, s⟩ (.mk span .conditionalExpression fs flags) := by
  obtain ⟨_, htest, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hquestion, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hyes, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hcolon, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hno, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children] using!
    (h.child htest).combine
      ((h.child hquestion).combine
      ((h.child hyes).combine
      ((h.child hcolon).combine (h.child hno))))

theorem Valid.functionType (h : Valid t table) {types : Option Items} {params : Items}
    {result : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.functionType.layout}
    (hd : resolveFunctionType src table types params result = some fs) :
    let s := combined (readOptionalItems t types)
      (combined (readItems t params) (lookup t result).all)
    Matches t.base.val ⟨s, s⟩ (.mk span .functionType fs flags) := by
  obtain ⟨_, htypes, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hparams, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hresult, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children] using!
    (h.optionalItems htypes).combine
      ((h.items hparams).combine (h.child hresult))

theorem Valid.constructorType (h : Valid t table) {pos : Usize} {modifier : Option NodeId}
    {types : Option Items} {params : Items} {result : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.constructorType.layout}
    (hd : resolveConstructorType src table pos modifier types params result = some fs) :
    let s := combined (readOptional t modifier)
      (combined (readOptionalItems t types)
      (combined (readItems t params) (lookup t result).all))
    Matches t.base.val ⟨s, s⟩ (.mk span .constructorType fs flags) := by
  obtain ⟨_, hmodifier, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, htypes, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hparams, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hresult, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, singleton_values] using!
    (h.optional hmodifier).combine
      ((h.optionalItems htypes).combine
      ((h.items hparams).combine (h.child hresult)))

theorem Valid.simpleArrow (h : Valid t table) {pos : Usize} {modifier : Option NodeId}
    {start : Usize} {param : NodeId} {marker : NodeId} {body : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.arrowFunction.layout}
    (hd : resolveSimpleArrow table pos modifier start param marker body = some fs) :
    let s := combined (readOptional t modifier)
      (combined (lookup t param).all
      (combined (lookup t marker).all (lookup t body).all))
    Matches t.base.val ⟨s, s⟩ (.mk span .arrowFunction fs flags) := by
  obtain ⟨_, hmodifier, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hparam, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hmarker, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hbody, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, singleton_values, Full.arrowSingleton] using!
    (h.optional hmodifier).combine
      ((h.child hparam).combine
      ((h.child hmarker).combine (h.child hbody)))

theorem Valid.parenArrow (h : Valid t table) {pos : Usize} {modifier : Option NodeId}
    {types : Option Items} {params : Items} {result : Option NodeId} {marker : NodeId}
    {body : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.arrowFunction.layout}
    (hd : resolveParenArrow src table pos modifier types params result marker body = some fs) :
    let s := combined (readOptional t modifier)
      (combined (readOptionalItems t types)
      (combined (readItems t params)
      (combined (readOptional t result)
      (combined (lookup t marker).all (lookup t body).all))))
    Matches t.base.val ⟨s, s⟩ (.mk span .arrowFunction fs flags) := by
  obtain ⟨_, hmodifier, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, htypes, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hparams, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hresult, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hmarker, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hbody, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children, singleton_values] using!
    (h.optional hmodifier).combine
      ((h.optionalItems htypes).combine
      ((h.items hparams).combine
      ((h.optional hresult).combine
      ((h.child hmarker).combine (h.child hbody)))))

end seedbed_typescript.parser.full.names
