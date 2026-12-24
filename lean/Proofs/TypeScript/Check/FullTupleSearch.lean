import Proofs.TypeScript.Check.FullTupleMember
import Proofs.TypeScript.Parser.FullCheckEdges
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.tuple

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem release_loop_eq (todo : Work) : release_loop todo = ok () := by
  induction todo with
  | End => rw [release_loop]
  | Visit h rest ih => rw [release_loop, ih]
  | Children h c b rest ih => rw [release_loop, ih]

private theorem release_eq (todo : Work) : release todo = ok () := by
  rw [release, release_loop_eq]

private def Finds (x : SourceFile) (todo : Work) (b : Bool) : Prop :=
  search_loop todo x ⦃ r => r = b ⦄

private theorem children_spec (all : Complete src x) (node : At src x h n)
    (ih : ∀ {i m}, m ∈ n.children → At src x i m → ∀ {tail b},
      Finds x tail b → Finds x (.Visit i tail) (Full.arrayRest m || b))
    (onlyRest : Bool) {c : Cursor} {xs : Full.CheckCursor.Edges}
    (suffix : (projection src x).suffix h c xs)
    (mem : ∀ e ∈ xs, e.2 ∈ n.children)
    {tail : Work} {b : Bool} (resume : Finds x tail b) :
    Finds x (.Children h c onlyRest tail) (Full.TupleCheck.hasArray onlyRest xs || b) := by
  induction xs generalizing c with
  | nil =>
    unfold Finds
    rw [search_loop]
    apply WP.spec_bind (next_spec all node suffix)
    intro got edge
    cases edge
    exact resume
  | cons pair xs step =>
    unfold Finds
    rw [search_loop]
    apply WP.spec_bind (next_spec all node suffix)
    intro got edge
    cases edge with
    | @cons key child role rest here _ later =>
      have continued := step later (fun e he => mem e (.tail _ he))
      apply WP.spec_bind (eligible_spec all here onlyRest)
      rintro _ rfl
      have head := ih (mem (role, child) (.head _)) here continued
      rw [Full.TupleCheck.hasArray, List.any_cons]
      dsimp only
      cases (!onlyRest || Full.restMember child) with
      | false =>
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte]
        exact continued
      | true =>
        simp only [Bool.true_and, Bool.or_assoc, ↓reduceIte]
        exact head

private theorem visit_spec {h : Handle} {n : Full.Node}
    (all : Complete src x) (node : At src x h n)
    {tail : Work} {b : Bool} (resume : Finds x tail b) :
    Finds x (.Visit h tail) (Full.arrayRest n || b) := by
  have children (onlyRest : Bool) :
      Finds x (.Children h initial onlyRest tail)
        (Full.TupleCheck.hasArray onlyRest n.childRoles || b) := by
    refine children_spec all node ?_ onlyRest ((projection src x).first node) ?_ resume
    · intro i m mem here ys ans next
      exact visit_spec all here next
    · intro e he
      rw [← n.childRoles_map]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
  unfold Finds
  rw [search_loop, Full.TupleCheck.array_eq]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [array_eq, tuple_eq, hdr.tag, Std.bind_ok]
  split
  · rw [release_eq, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl
  · split
    · exact children true
    · apply WP.spec_bind (wrapper_spec all node hdr.tag)
      rintro _ rfl
      split
      · exact children false
      · exact resume
termination_by sizeOf n
decreasing_by exact Full.Node.child_lt mem

theorem array_rest_spec (all : Complete src x) (node : At src x h n) :
    array_rest x h ⦃ r => r = Full.arrayRest n ⦄ := by
  have stop : Finds x .End false := by
    rw [Finds, search_loop, WP.spec_ok]
  have result := visit_spec all node stop
  rw [Bool.or_false] at result
  rw [array_rest, search]
  exact result

end seedbed_typescript.check.tuple
