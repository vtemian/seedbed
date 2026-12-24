import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

def Node.exportParts : Node → Option (Bool × Option Node × Option Node × Option Node)
  | .mk _ .exportDeclaration fields _ =>
    let .optionalMany _ (.flag typed (.optional clause (.optional spec
      (.derived (.optional attrs .nil))))) := fields
    some (typed, clause, spec, attrs)
  | _ => none

theorem Node.reExport_parts {span : Span} {typed : Bool} {clause : Option Node} {source : Option ExportSource} :
    (Node.reExport ctx span typed clause source).exportParts =
      some (typed, clause, source.map ExportSource.specifier, source.bind ExportSource.attributes) := rfl

theorem Node.reExport_attributes {span : Span} {typed : Bool} {clause spec : Option Node}
    {source : Option ExportSource} {attrs : Node}
    (h : (Node.reExport ctx span typed clause source).exportParts = some (typed, clause, spec, some attrs)) :
    ∃ n, spec = some n ∧ source = some ⟨n, some attrs⟩ := by
  rw [Node.reExport_parts] at h
  cases source with
  | none => cases h
  | some s =>
    obtain ⟨n, a⟩ := s
    change some (typed, clause, some n, a) = some (typed, clause, spec, some attrs) at h
    cases h
    exact ⟨n, rfl, rfl⟩

theorem exportSource_hit {source : ExportSource} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos exportSource = .hit source stop tr) :
    ∃ kw q first last, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwFrom ∧
      call .module_specifier ctx kw.span.stop = .hit source.specifier q first ∧
      Doc.eval src.entry src.bytes call ctx q (opt (r := .export_declaration) (attachedAttributes false)) =
        .hit source.attributes stop last ∧
      tr = ⟨kw :: (first.tokens ++ last.tokens), first.marks ++ last.marks⟩ := by
  obtain ⟨⟨_, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨q, _, last, hf, ha, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨⟨kw, _⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hf
  obtain ⟨_, _, first, hm, hc, rfl⟩ := Doc.eval_seq_hit.mp pair
  obtain ⟨⟨_, _⟩, head, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hd, hk, rfl⟩ := Doc.eval_seq_hit.mp head
  obtain ⟨_, _, rfl, rfl⟩ := signatureDelimiter_hit hd
  obtain ⟨hs, kind, _, rfl, rfl⟩ := typeKeyword_hit strict hk
  rw [Doc.eval_cut_hit, Doc.eval] at hc
  split at hc
  · have impossible := (Doc.eval_validate_hit.mp hc).2
    cases impossible
  · exact ⟨kw, q, first, last, hs, kind, hc, ha, by simp [Derivation.append]⟩

theorem exportPart_hit {label : Alternative .export_declaration} {required : Bool}
    {clause : Body .export_declaration (Option Node)} {node : Node} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (exportPart label clause required) = .hit node stop tr) :
    ∃ kw phase names source p q s term first second third last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwExport ∧
      Doc.eval src.entry src.bytes call (ctx.enter .exportBody) kw.span.stop (opt (r := .export_declaration) (typeKeyword .kwType)) =
        .hit phase p first ∧
      Doc.eval src.entry src.bytes call (ctx.enter .exportBody) p clause = .hit names q second ∧
      Doc.eval src.entry src.bytes call (ctx.enter .exportBody) q (exportFrom required) = .hit source s third ∧
      (required = true → source.isSome = true) ∧
      call .terminator (ctx.enter .exportBody) s = .hit term stop last ∧
      node = Node.reExport ctx ⟨kw.span.start, stop⟩ phase.isSome names source ∧
      node.children = names.toList ++ (source.map ExportSource.specifier).toList ++
        (source.bind ExportSource.attributes).toList ∧
      tr.marks = ⟨.export_declaration, label.val, pos, stop⟩ ::
        (first.marks ++ second.marks ++ third.marks ++ last.marks) := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, phase, names, source, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, hb, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, _, rfl, rfl⟩ := typeKeyword_hit strict hk
  rw [Doc.eval_within] at hb
  obtain ⟨p, first, _, ht, hn, rfl⟩ := Doc.eval_seq_hit.mp hb
  obtain ⟨q, second, _, hc, hr, rfl⟩ := Doc.eval_seq_hit.mp hn
  obtain ⟨s, third, last, hf, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  have localStrict : (ctx.enter .exportBody).flags.typeProbe = false := strict
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit localStrict he
  refine ⟨kw, phase, names, source, p, q, s, term, first, second, third, last,
    hs, kind, ht, hc, hf, ?_, ending, rfl, ?_, by simp [Derivation.append]⟩
  · intro h
    subst required
    obtain ⟨_, _, rfl⟩ := Doc.eval_map_hit.mp hf
    rfl
  · simp [Node.reExport, Node.inContext, Node.children, Fields.children]

end Spec.TypeScript.Full
