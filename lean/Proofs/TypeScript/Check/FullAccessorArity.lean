import Proofs.TypeScript.Check.FullAccessorSource
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.accessor_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem setter_spec (all : Complete (specSource src) x)
    (present : At (specSource src) x h n) (key : Full.Node) (span : text.Span)
    (he : specSpan span = key.span) :
    setter x span h ⦃ r => Found r (Full.Signatures.setter key n) ⦄ := by
  rw [setter, Full.Signatures.setter]
  apply WP.spec_bind (roles.read_spec (key := 3#usize) (role := "dotDotDotToken") all present rfl)
  intro r rel
  generalize n.atRole "dotDotDotToken" = opt at rel ⊢
  cases rel with
  | some hdr => exact report_spec (marks.emit_setter_rest_spec _ _ hdr.span)
  | none =>
    apply WP.spec_bind (roles.read_spec (key := 5#usize) (role := "questionToken") all present rfl)
    intro q viewed
    generalize n.atRole "questionToken" = question at viewed ⊢
    cases viewed with
    | some hdr => exact report_spec (marks.emit_setter_optional_spec _ _ hdr.span)
    | none =>
      apply WP.spec_bind (has_spec (key := 7#usize) (role := "initializer") all present rfl)
      rintro _ rfl
      cases n.hasRole "initializer"
      · exact (WP.spec_ok _).mpr .none
      · exact report_spec (marks.emit_setter_default_spec _ _ he)

private theorem param_slot (on : n.kind.accessor = true) :
    (n.kind.layout.map Full.Slot.name)[3]? = some "parameters" := by
  rw [List.getElem?_map, (layout on).1]
  rfl

private theorem end_setter_spec (all : Complete (specSource src) x)
    (present : At (specSource src) x h n) (on : n.kind.accessor = true)
    (key : Full.Node) (span : text.Span) (he : specSpan span = key.span)
    (i : Usize) (p : Full.Node) (atIndex : (n.childrenAt "parameters")[i.val]? = some p) :
    end_setter x h span i ⦃ r => Found r (Full.Signatures.endSetter n key p) ⦄ := by
  rw [end_setter, Full.Signatures.endSetter]
  apply WP.spec_bind (has_spec (key := 6#usize) (role := "type") all present rfl)
  rintro _ rfl
  cases n.hasRole "type" with
  | true => exact report_spec (marks.emit_setter_return_spec _ _ he)
  | false =>
    have get := children_spec (k := 3#usize) (role := "parameters") all present (param_slot on) i
    rw [atIndex] at get
    apply WP.spec_bind get
    intro r rel
    cases rel with
    | some good => exact setter_spec all good key span he

private theorem starts_this_spec (all : Complete (specSource src) x)
    (present : At (specSource src) x h n) (on : n.kind.accessor = true)
    (p : Full.Node) (first : (n.childrenAt "parameters")[0]? = some p) :
    starts_this src x h ⦃ r => r = Full.Signatures.isThis (specSource src) p ⦄ := by
  have get := children_spec (k := 3#usize) (role := "parameters") all present (param_slot on) 0#usize
  rw [show (0#usize).val = 0 from rfl, first] at get
  rw [starts_this]
  apply WP.spec_bind get
  intro r rel
  cases rel with
  | some good => exact starts_receiver_spec all good

theorem arity_spec (all : Complete (specSource src) x) (present : At (specSource src) x h n)
    (on : n.kind.accessor = true) (key : Full.Node) (span : text.Span)
    (he : specSpan span = key.span) (get : Bool) :
    arity src x h span get ⦃ r => Found r
      (Full.Signatures.arity (specSource src) n key get (n.childrenAt "parameters")) ⦄ := by
  rw [arity]
  apply WP.spec_bind (many_spec (k := 3#usize) (role := "parameters") all present (layout on).1)
  rintro _ ⟨m, _, rfl, _, _, _, count, _⟩
  generalize children : n.childrenAt "parameters" = ps at count ⊢
  dsimp only
  match ps with
  | [] =>
    have zero : m.count = 0#usize := by
      simp only [List.length_nil] at count
      scalar_tac
    rw [zero]
    cases get
    · exact report_spec (marks.emit_setter_arity_spec _ _ he)
    · exact (WP.spec_ok _).mpr .none
  | [p] =>
    have one : m.count = 1#usize := by
      simp only [List.length_cons, List.length_nil] at count
      scalar_tac
    rw [one]
    have atFirst : (n.childrenAt "parameters")[0]? = some p := by rw [children]; rfl
    cases get with
    | false => exact end_setter_spec all present on key span he 0#usize p atFirst
    | true =>
      apply WP.spec_bind (starts_this_spec all present on p atFirst)
      rintro _ rfl
      rw [Full.Signatures.arity]
      cases Full.Signatures.isThis (specSource src) p
      · exact report_spec (marks.emit_getter_arity_spec _ _ he)
      · exact (WP.spec_ok _).mpr .none
  | [a, p] =>
    have two : m.count = 2#usize := by
      simp only [List.length_cons, List.length_nil] at count
      scalar_tac
    rw [two]
    cases get with
    | true => exact report_spec (marks.emit_getter_arity_spec _ _ he)
    | false =>
      apply WP.spec_bind (starts_this_spec all present on a (by rw [children]; rfl))
      rintro _ rfl
      rw [Full.Signatures.arity]
      cases Full.Signatures.isThis (specSource src) a
      · exact report_spec (marks.emit_setter_arity_spec _ _ he)
      · exact end_setter_spec all present on key span he 1#usize p (by rw [children]; rfl)
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at count
    have ne0 : m.count ≠ 0#usize := by scalar_tac
    have ne1 : m.count ≠ 1#usize := by scalar_tac
    have ne2 : m.count ≠ 2#usize := by scalar_tac
    cases get <;> simp only [ne0, ne1, ne2, ↓reduceIte, Bool.false_eq_true]
    · exact report_spec (marks.emit_setter_arity_spec _ _ he)
    · exact report_spec (marks.emit_getter_arity_spec _ _ he)

end seedbed_typescript.check.accessor_check
