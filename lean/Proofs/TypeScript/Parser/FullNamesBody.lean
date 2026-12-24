import Proofs.TypeScript.Parser.FullNamesRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {src : Source} {t : Table} {table : full.Table} {v : Full.Node}
  {span : Span} {flags : Full.Flags}

theorem matches_plain {base : Nat} {s : Status} (same : v.parameterBody = v.completeNames)
    (h : Agrees base s v.completeNames) : Matches base ⟨s, s⟩ v :=
  ⟨h, by rw [same]; exact h⟩

private theorem replaced {mods : Initial.Items Full.Node} {n : Full.Node}
    {fs : Full.Fields Full.Node Full.Kind.parameter.layout}
    (h : addModifiers mods n = some fs) :
    let after := Full.Node.mk span .parameter fs flags
    after.parameterBody = n.parameterBody ∧
    after.completeNames = (mods.values.all Full.Node.completeNames && n.parameterBody) := by
  unfold addModifiers at h
  split at h
  · cases h
    constructor
    · rfl
    · erw [Full.Node.completeNames_mk]
      simp [Full.Fields.children, Full.Node.parameterBody]
  · contradiction

theorem Valid.modified (h : Valid t table) {mods : Items} {id : NodeId}
    {fs : Full.Fields Full.Node Full.Kind.parameter.layout}
    (hd : resolveModifiedParameter src table mods id = some fs) :
    Matches t.base.val
      ⟨combined (readItems t mods) (lookup t id).body, (lookup t id).body⟩
      (.mk span .parameter fs flags) := by
  obtain ⟨m, hm, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨n, hn, added⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨body, all⟩ := replaced (span := span) (flags := flags) added
  have good := (h.readNode hn).2
  exact ⟨by rw [all]; exact (h.items hm).combine good, by rw [body]; exact good⟩

theorem Valid.parameter (h : Valid t table) {mods : Option Items} {id : NodeId}
    {dots question ty init : Option NodeId} {fs : Full.Fields Full.Node Full.Kind.parameter.layout}
    (hd : resolveParameter src table mods dots id question ty init = some fs) :
    let tail := combined (readOptional t question) (combined (readOptional t ty) (readOptional t init))
    let body := combined (readOptional t dots) (combined (lookup t id).all tail)
    Matches t.base.val ⟨combined (readOptionalItems t mods) body, body⟩
      (.mk span .parameter fs flags) := by
  obtain ⟨_, hm, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hdots, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hn, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hv, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  have tail := (h.optional hq).combine ((h.optional ht).combine (h.optional hv))
  have body := (h.optional hdots).combine ((h.child hn).combine tail)
  constructor
  · erw [Full.Node.completeNames_mk]
    simpa [Full.Fields.children] using! (h.optionalItems hm).combine body
  · rw [Full.Node.parameterBody]
    simpa [Full.Fields.children] using! body

theorem Valid.typeParameter (h : Valid t table) {mods : Option Items} {id : NodeId}
    {bound deflt expr : Option NodeId} {fs : Full.Fields Full.Node Full.Kind.typeParameter.layout}
    (hd : resolveTypeParameter src table mods id bound deflt expr = some fs) :
    let tail := combined (readOptional t bound) (combined (readOptional t deflt) (readOptional t expr))
    let s := combined (readOptionalItems t mods) (combined (lookup t id).all tail)
    Matches t.base.val ⟨s, s⟩ (.mk span .typeParameter fs flags) := by
  obtain ⟨_, hm, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hn, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, hdef, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, he, last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  have tail := (h.optional hb).combine ((h.optional hdef).combine (h.optional he))
  apply matches_plain rfl
  erw [Full.Node.completeNames_mk]
  simpa [Full.Fields.children] using! (h.optionalItems hm).combine ((h.child hn).combine tail)

theorem Valid.thisParameter (h : Valid t table) {ty : Option NodeId} {target : Option Full.Node}
    (start stop : Usize) (ht : resolveOptional table ty = some target) :
    let id := Full.Node.mk ⟨start.val, stop.val⟩ .identifier (.derived .nil) flags
    let s := combined (readName start stop) (readOptional t ty)
    Matches t.base.val ⟨s, s⟩ (.mk span .parameter (.optionalMany none (.optional none
      (.optional (some id) (.optional none (.optional target (.optional none .nil)))))) flags) := by
  have good := (readName_agrees t.base.val start stop).combine (h.optional ht)
  constructor
  · erw [Full.Node.completeNames_mk]
    simp [Full.Fields.children]
    erw [Full.Node.completeNames_mk]
    simpa [Full.Fields.children] using! good
  · rw [Full.Node.parameterBody]
    simp [Full.Fields.children]
    erw [Full.Node.completeNames_mk]
    simpa [Full.Fields.children] using! good

end seedbed_typescript.parser.full.names
