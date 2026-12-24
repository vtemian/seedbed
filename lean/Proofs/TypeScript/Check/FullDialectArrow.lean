import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckDialectRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.dialect

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem parameter_eq (tag : Tag) :
    type_parameter tag = ok (tag.view == .typeParameter) := by
  cases tag <;> rfl

private theorem parameter_spec (all : Complete src x) (incoming : At src x h n) :
    parameter x h ⦃ r => r.map specSpan = Full.DialectCheck.unconstrained n ⦄ := by
  unfold parameter
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [parameter_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  by_cases on : n.kind = .typeParameter
  · simp only [on, ↓reduceIte, Full.DialectCheck.unconstrained]
    apply WP.spec_bind (at_spec (k := 2#usize) (role := "constraint") all incoming
      (by rw [on]; rfl))
    intro found left
    generalize n.atRole "constraint" = result at left ⊢
    cases left with
    | none => exact (WP.spec_ok _).mpr (congrArg some hdr.span)
    | some present => exact (WP.spec_ok _).mpr rfl
  · simp only [on, ↓reduceIte, Full.DialectCheck.constraint_absent on]
    exact (WP.spec_ok _).mpr (congrArg some hdr.span)

private theorem arrow_child (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .arrowFunction) {vs : Initial.Items Full.Node} {p : Full.Node}
    (hit : n.itemsAt "typeParameters" = some vs) (one : vs.values = [p]) :
    child x h 1#usize 0#usize ⦃ r => ChildView src x r (some p) ⦄ := by
  have shape : n.kind.layout[1]? = some (.optionalMany "typeParameters") := by rw [on]; rfl
  have got := at_spec (k := 1#usize) (role := "typeParameters") all incoming
    (by rw [on]; rfl)
  rw [Full.CheckView.atRole_eq, Full.CheckView.optional_at shape, hit] at got
  simpa [one] using got

private theorem one_value {xs : List Full.Node} (size : xs.length = 1) :
    ∃ p, xs = [p] := by
  rcases xs with _ | ⟨p, _ | ⟨_, tail⟩⟩
  · cases size
  · exact ⟨p, rfl⟩
  · simp at size

private theorem list_skip (vs : Initial.Items Full.Node) (ne : vs.values.length ≠ 1) :
    Full.DialectCheck.arrowList (some vs) = none := by
  obtain ⟨_, values, _⟩ := vs
  change values.length ≠ 1 at ne
  rcases values with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · exact False.elim (ne rfl)
  · rfl

private theorem trailing_skip (vs : Initial.Items Full.Node) (tr : vs.trailingComma = true) :
    Full.DialectCheck.arrowList (some vs) = none := by
  obtain ⟨span, values, trailing⟩ := vs
  change trailing = true at tr
  subst trailing
  rcases values with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

theorem arrow_spec (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .arrowFunction) :
    arrow x h ⦃ r => r.map specSpan = Full.DialectCheck.arrowList (n.itemsAt "typeParameters") ⦄ := by
  unfold arrow
  apply WP.spec_bind (group_spec (k := 1#usize) (role := "typeParameters") all incoming
    (by rw [on]; rfl))
  intro group rel
  generalize hit : n.itemsAt "typeParameters" = ts at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some m vs span count trailing =>
    dsimp only
    by_cases one : m.count = 1#usize
    · have length : vs.values.length = 1 := by rw [← count, one]; rfl
      obtain ⟨p, single⟩ := one_value length
      cases last : m.trailing_comma
      · have clean : vs.trailingComma = false := trailing.symm.trans last
        simp only [one, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (arrow_child all incoming on hit single)
        intro param hp
        cases hp with
        | some present =>
          have selected : Full.DialectCheck.arrowList (some vs) =
              Full.DialectCheck.unconstrained p := by
            obtain ⟨start, values, tail⟩ := vs
            change values = [p] at single
            change tail = false at clean
            subst values tail
            rfl
          rw [selected]
          exact parameter_spec all present
      · simp only [one, ↓reduceIte,
          trailing_skip vs (trailing.symm.trans last)]
        exact (WP.spec_ok _).mpr rfl
    · have ne : vs.values.length ≠ 1 := by scalar_tac
      simp only [one, ↓reduceIte, list_skip vs ne]
      exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.dialect
