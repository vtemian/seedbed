import Proofs.TypeScript.Check.FullAttributeSeen
import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckAttributes
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.attribute

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}

private theorem namespaced_eq (tag : Tag) :
    namespaced tag = ok (tag.view == .jsxNamespacedName) := by
  cases tag <;> rfl

private theorem property_eq (tag : Tag) : property tag = ok (tag.view == .jsxAttribute) := by
  cases tag <;> rfl

private theorem expression_eq (tag : Tag) : expression tag = ok (tag.view == .jsxExpression) := by
  cases tag <;> rfl

theorem attributes_eq (tag : Tag) : attributes tag = ok (tag.view == .jsxAttributes) := by
  cases tag <;> rfl

theorem spelling_spec (all : Complete src file) (incoming : At src file h n)
    {info : Header} (valid : HeaderRel info n) :
    spelling file h info ⦃ k => k.bytes src = Full.jsxNameKey src n ⦄ := by
  simp only [spelling, namespaced_eq, valid.tag, Std.bind_ok, beq_iff_eq]
  split
  next yes =>
    obtain ⟨first, last, hns, hlocal, result⟩ := Full.AttributeCheck.namespaced src yes
    have ns := at_spec (k := 0#usize) (role := "namespace") all incoming (by rw [yes]; rfl)
    have suffix := at_spec (k := 1#usize) (role := "name") all incoming (by rw [yes]; rfl)
    rw [hns] at ns
    rw [hlocal] at suffix
    apply WP.spec_bind ns
    intro got mapped
    cases mapped with
    | some left =>
      apply WP.spec_bind (all.header left)
      rintro _ ⟨a, rfl, va⟩
      apply WP.spec_bind suffix
      intro got mapped
      cases mapped with
      | some right =>
        apply WP.spec_bind (all.header right)
        rintro _ ⟨b, rfl, vb⟩
        simp only [WP.spec_ok, result, key.Key.bytes, key.Key.suffix, va.span, vb.span]
  next off =>
    simp only [WP.spec_ok, key.Key.bytes, key.Key.suffix, valid.span,
      Full.AttributeCheck.ordinary src off, List.append_nil]

theorem empty_spec (all : Complete src file) {value : Option Handle} {v : Option Full.Node}
    (init : ChildView src file value v) :
    empty file value ⦃ r => r.map specSpan = v.bind Full.AttributeCheck.emptyExpr ⦄ := by
  cases init with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some k n present =>
    unfold empty
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, rel⟩
    simp only [expression_eq, rel.tag, Std.bind_ok, Option.bind_some,
      Full.AttributeCheck.emptyExpr]
    by_cases active : n.kind = .jsxExpression
    · simp only [active, beq_self_eq_true, Bool.true_and, ↓reduceIte]
      apply WP.spec_bind (at_spec (k := 1#usize) (role := "expression") all present
        (by rw [active]; rfl))
      intro result view
      generalize n.atRole "expression" = expr at view ⊢
      cases view
      · exact (WP.spec_ok _).mpr (congrArg some rel.span)
      · exact (WP.spec_ok _).mpr rfl
    · have off : (n.kind == .jsxExpression) = false := by simp [active]
      simp only [off, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact (WP.spec_ok _).mpr rfl

def Entry.view (src : Source) (e : Entry) : Full.AttributeCheck.Entry :=
  ⟨e.spelling.bytes src, specSpan e.span, e.empty.map specSpan⟩

theorem read_spec (all : Complete src file) (incoming : At src file h n) :
    read file h ⦃ r => r.map (Entry.view src) = Full.AttributeCheck.read src n ⦄ := by
  rw [read]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, rel⟩
  simp only [property_eq, rel.tag, Std.bind_ok, Full.AttributeCheck.read, beq_iff_eq]
  split
  next yes =>
    obtain ⟨keyNode, nameAt⟩ := Full.AttributeCheck.attribute yes
    have lookup := at_spec (k := 0#usize) (role := "name") all incoming (by rw [yes]; rfl)
    rw [nameAt] at lookup
    apply WP.spec_bind lookup
    intro id view
    cases view with
    | some found =>
      apply WP.spec_bind (all.header found)
      rintro _ ⟨keyInfo, rfl, ok⟩
      apply WP.spec_bind (spelling_spec all found ok)
      intro keyData correct
      apply WP.spec_bind (at_spec (k := 1#usize) (role := "initializer") all incoming
        (by rw [yes]; rfl))
      intro value hv
      apply WP.spec_bind (empty_spec all hv)
      intro issue hi
      simp only [WP.spec_ok, Entry.view, nameAt, Option.map_some, ok.span, correct, hi]
  next off => exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.attribute
