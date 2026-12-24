import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {value : Node} {tr : Derivation}

theorem missingQualifiedName_strict {src : Read.Input} (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos missingQualifiedName = .fail .miss := by
  simp [missingQualifiedName, Doc.eval, strict]

theorem missingQualifiedName_result {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos missingQualifiedName =
      if ctx.flags.typeProbe && !propertyWord t then
        .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
      else .fail .miss := by
  cases hp : ctx.flags.typeProbe <;> cases hw : propertyWord t <;>
    simp [missingQualifiedName, eval, hp, hs, hw, Derivation.append]

theorem Read.missingQualifiedName_result {src : Read.Input} {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos missingQualifiedName =
      if ctx.flags.typeProbe && !propertyWord t then
        .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
      else .fail .miss := by
  cases hp : ctx.flags.typeProbe <;> cases hw : propertyWord t <;>
    simp [missingQualifiedName, Doc.eval, hp, hs, hw, Derivation.append]

theorem missingQualifiedName_hit {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos missingQualifiedName = .hit value stop tr ↔
      ctx.flags.typeProbe = true ∧ (∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
        propertyWord t = false) ∧ value = Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil) ∧
        stop = pos ∧ tr = {} := by
  cases hp : ctx.flags.typeProbe with
  | false => simp [missingQualifiedName_strict hp]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [missingQualifiedName, Doc.eval, hp, hs]
    | ok t =>
      rw [Read.missingQualifiedName_result hs]
      cases hw : propertyWord t <;> simp [hp, hw] <;> grind

theorem qualifiedName_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos qualifiedName = .hit value stop tr) :
    value.kind ≠ .privateIdentifier ∧ ∃ dot t inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dot ∧ dot.kind = .dot ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal = .ok t ∧ t.kind ≠ .less ∧
      call .property_access ctx dot.span.stop = .hit value stop inner ∧
      tr = ⟨dot :: inner.tokens, ⟨.qualified_name, "dot", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨dot, t, n⟩, h, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hd, htail, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hd
  obtain ⟨_, _, _, hg, hv, rfl⟩ := Doc.eval_seq_hit.mp htail
  obtain ⟨hr, hn⟩ := Doc.eval_validate_hit.mp hv
  simp only [Doc.eval_choice, missingQualifiedName_strict strict, choiceReply] at hr
  obtain ⟨⟨_, _⟩, ha, rfl⟩ := Doc.eval_map_hit.mp hr
  obtain ⟨_, _, inner, hp, hc, rfl⟩ := Doc.eval_seq_hit.mp ha
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hp).1
  cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
  | error => simp [Doc.eval, ht] at hg
  | ok u =>
    rw [Doc.peek_guard _ ht] at hg
    by_cases hu : u.kind = .less
    · simp [hu] at hg
    simp [hu] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    exact ⟨by simpa [strict] using hn, dot, u, inner, hs, hk, ht, hu,
      Doc.eval_cut_hit.mp hc, by simp [Derivation.append]⟩

theorem qualifiedName_private {src : Read.Input} {dot t : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dot) (hd : dot.kind = .dot)
    (ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal = .ok t)
    (hk : t.kind ≠ .less) (hw : propertyWord t = true)
    (hc : call .property_access ctx dot.span.stop = .hit value stop tr)
    (hp : value.kind = .privateIdentifier) :
    Doc.eval src.entry src.bytes call ctx pos qualifiedName =
      if ctx.flags.typeProbe then
        .hit value stop ⟨dot :: tr.tokens, ⟨.qualified_name, "dot", pos, stop⟩ :: tr.marks⟩
      else .fail (.syntaxError value.span.stop) := by
  rw [qualifiedName, Doc.eval_tag, ite_eq_left (by rfl)]
  cases hb : ctx.flags.typeProbe <;>
    simp [Doc.eval, tok, hs, hd, ht, hk, Read.missingQualifiedName_result ht, requiredProperty,
      hw, hc, hp, hb, markReply, Derivation.append]

def EntityEnd (src : Source) (ctx : Context) (p stop : Nat) (tr : Derivation) : Prop :=
  ∃ t, scan src p .normal ctx.mode = .ok t ∧
    ((t.kind ≠ .dot ∧ stop = p ∧ tr = {}) ∨
      (t.kind = .dot ∧ ∃ next, scan src t.span.stop .normal ctx.mode = .ok next ∧
        next.kind = .less ∧ stop = t.span.stop ∧
        tr = ⟨[t], [⟨.entity_name, "type_dot", p, stop⟩]⟩))

theorem afterDot {dot : Token}
    (miss : eval src call ctx pos qualifiedName = .fail .miss)
    (hs : scan src pos .normal ctx.mode = .ok dot) (hk : dot.kind = .dot) :
    ∃ t, scan src dot.span.stop .normal ctx.mode = .ok t ∧ t.kind = .less := by
  rw [qualifiedName, eval_tag, ite_eq_left (by rfl)] at miss
  cases ht : scan src dot.span.stop .normal ctx.mode with
  | error => simp [eval, tok, hs, hk, ht, markReply] at miss
  | ok t =>
    refine ⟨t, rfl, ?_⟩
    by_cases h : t.kind = .less
    · exact h
    simp [eval, tok, hs, hk, ht, h, missingQualifiedName_result ht, requiredProperty, markReply] at miss
    by_cases hm : ctx.flags.typeProbe = true ∧ propertyWord t = false <;> simp [hm] at miss
    by_cases hw : propertyWord t = true ∨ t.kind = .eof
    · simp [hw] at miss
      cases hc : call .property_access ctx dot.span.stop with
      | fail reason => cases reason <;> simp [hc] at miss
      | hit name =>
        by_cases hp : ctx.flags.typeProbe = false ∧ name.kind = .privateIdentifier <;>
          simp [hc, hp] at miss
    · simp [hw] at miss

theorem entityName_hit (hit : run grammar src (d + 2) .entity_name ctx pos = .hit value stop tr) :
    ∃ head q first rest p middle last,
      run grammar src (d + 1) .identifier_or_keyword ctx pos = .hit head q first ∧
      Repeated (fun i => markReply .entity_name "qualified" i
        (run grammar src (d + 1) .qualified_name ctx i)) q rest p middle ∧
      EntityEnd src ctx p stop last ∧ value = rest.foldl (Node.qualify ctx) head ∧
      tr = ({ first with marks := ⟨.entity_name, "head", pos, q⟩ :: first.marks } : Derivation).append
        (middle.append last) := by
  change eval src (run grammar src (d + 1)) ctx pos entityName = _ at hit
  dsimp only [entityName] at hit
  obtain ⟨⟨head, rest, dot⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, ht, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, first, hhead, rfl⟩ := eval_tag_hit.mp hh
  obtain ⟨p, middle, last, hm, hd, rfl⟩ := eval_seq_hit.mp ht
  have steps := (eval_many_hit.mp hm).2
  simp only [eval_tag, ite_eq_left (show enabled .entity_name ⟨"qualified", by decide⟩ ctx = true
    from rfl), eval_ref] at steps
  refine ⟨head, q, first, rest, p, middle, last, hhead, steps, ?_, rfl, rfl⟩
  rw [eval_opt, eval_tag, ite_eq_left (by rfl)] at hd
  cases hs : scan src p .normal ctx.mode with
  | error => simp [tok, eval, hs, markReply, optReply] at hd
  | ok t =>
    refine ⟨t, hs, ?_⟩
    by_cases hk : t.kind = .dot
    · have miss := steps.last_miss
      have hm : run grammar src (d + 1) .qualified_name ctx p = .fail .miss := by
        cases hq : run grammar src (d + 1) .qualified_name ctx p <;> simp [markReply, hq] at miss
        rw [miss]
      obtain ⟨next, ht, hu⟩ := afterDot (call := run grammar src d) hm hs hk
      simp [tok, nextKind, eval, hs, hk, ht, hu, markReply, optReply, Derivation.append] at hd
      exact .inr ⟨hk, next, ht, hu, hd.2.1.symm, by rw [← hd.2.1]; exact hd.2.2.symm⟩
    · simp [tok, eval, hs, hk, markReply, optReply] at hd
      exact .inl ⟨hk, hd.2.1.symm, hd.2.2.symm⟩

end Spec.TypeScript.Full
