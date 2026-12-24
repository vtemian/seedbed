import Proofs.TypeScript.Check.FullTupleSearch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.tuple

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

def Problem.view : Problem → Full.TupleCheck.Choice
  | .Required s => (⟨"required", by decide⟩, specSpan s)
  | .Repeated s => (⟨"repeated_rest", by decide⟩, specSpan s)
  | .AfterRest s => (⟨"optional_after_rest", by decide⟩, specSpan s)
  | .Trailing s => (⟨"trailing_optional", by decide⟩, specSpan s)
  | .Misplaced s => (⟨"misplaced_rest", by decide⟩, specSpan s)

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem order_loop_spec (all : Complete src x) (node : At src x h n)
    {c : Cursor} {xs : Full.CheckCursor.Edges}
    (suffix : (projection src x).suffix h c xs) (o r : Bool) :
    order_loop c x h o r ⦃ got =>
      got.map Problem.view = Full.tupleOrder o r (xs.map Prod.snd) ⦄ := by
  induction xs generalizing c o r with
  | nil =>
    rw [order_loop]
    apply WP.spec_bind (next_spec all node suffix)
    intro got edge
    cases edge
    rw [WP.spec_ok, List.map_nil, Full.tupleOrder]
    rfl
  | cons pair xs ih =>
    rw [order_loop]
    apply WP.spec_bind (next_spec all node suffix)
    intro got edge
    cases edge with
    | @cons key member role rest here _ later =>
      rw [List.map_cons, Full.TupleCheck.order_eq]
      apply WP.spec_bind (all.header here)
      rintro _ ⟨info, rfl, hdr⟩
      apply WP.spec_bind (optional_member_spec all here hdr.tag)
      rintro _ rfl
      split
      · split
        · exact (WP.spec_ok _).mpr (by simp [Problem.view, hdr.span])
        · exact ih later true r
      · apply WP.spec_bind (rest_member_spec all here hdr.tag)
        rintro _ rfl
        split
        · apply WP.spec_bind (array_rest_spec all here)
          rintro _ rfl
          cases r <;> cases fixed : Full.arrayRest member <;>
            simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
              Bool.false_eq_true, ↓reduceIte]
          · exact ih later o false
          · exact ih later o true
          · exact ih later o true
          · exact (WP.spec_ok _).mpr (by simp [Problem.view, hdr.span])
        · split
          · exact (WP.spec_ok _).mpr (by simp [Problem.view, hdr.span])
          · exact ih later o r

theorem order_spec (all : Complete src x) (node : At src x h n) :
    order x h initial false false ⦃ got =>
      got.map Problem.view = Full.tupleOrder false false n.children ⦄ := by
  rw [order, ← n.childRoles_map]
  exact order_loop_spec all node ((projection src x).first node) false false

theorem bad_type_spec (all : Complete src x) (node : At src x h n)
    (on : n.kind = .namedTupleMember) :
    bad_type x h ⦃ got => got.map Problem.view =
      (n.atRole "type").bind Full.TupleCheck.badType ⦄ := by
  rw [bad_type]
  apply WP.spec_bind (at_spec (k := 3#usize) (role := "type") all node (by rw [on]; rfl))
  intro found rel
  generalize n.atRole "type" = ty at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key t present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [optional_eq, rest_eq, hdr.tag, Std.bind_ok, Option.bind_some, Full.TupleCheck.badType]
    split
    · exact (WP.spec_ok _).mpr (by simp [Problem.view, hdr.span])
    · split
      · exact (WP.spec_ok _).mpr (by simp [Problem.view, hdr.span])
      · exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.tuple
