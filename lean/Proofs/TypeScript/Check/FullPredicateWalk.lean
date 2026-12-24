import Proofs.TypeScript.Check.FullTypePath
import Proofs.TypeScript.Check.FullBindingOwner
import Proofs.TypeScript.Check.FullChoiceReservedTypeNameBody
import Proofs.TypeScript.Check.FullTupleSearch
import Spec.TypeScript.Full.CheckPredicateState
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.predicate_walk

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open tuple (Work release_eq)

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {key : check_keys.Key} {xs : List Nat}

theorem matches_spec {info : Header} (read : key.Reads src xs) (hdr : HeaderRel info n) :
    (do
      let spelling ← reserved_type_name.decoded src info
      check_keys.present_equal src (some key) spelling)
    ⦃ r => r = (n.decodedName (specSource src) == some xs) ⦄ := by
  apply WP.spec_bind (reserved_type_name.decoded_spec hdr src)
  intro got valid
  exact check_keys.present_equal_spec (.some read) valid

private theorem selected_eq {r : Role} {role : String} (rel : RoleRel r role) (elements : Bool) :
    selected elements r = ok (role == if elements then "elements" else "name") := by
  rw [selected]
  cases elements
  · have eq := type_path.role_eq rel 4#usize "name" rfl
    by_cases h : r = 4#usize
    · simp [h, eq.mp h]
    · simp [h, mt eq.mpr h]
  · have eq := type_path.role_eq rel 47#usize "elements" rfl
    by_cases h : r = 47#usize
    · simp [h, eq.mp h]
    · simp [h, mt eq.mpr h]

private def Finds (src : Slice U8) (x : SourceFile) (key : check_keys.Key)
    (todo : Work) (b : Bool) : Prop :=
  search_loop todo src x key ⦃ r => r = b ⦄

private theorem children_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (read : key.Reads src xs)
    (ih : ∀ {i m}, m ∈ n.children → At (specSource src) x i m → ∀ {tail b},
      Finds src x key tail b →
      Finds src x key (.Visit i tail) (Full.Predicate.binds (specSource src) xs m || b))
    (elements : Bool) {c : Cursor} {edges : Full.CheckCursor.Edges}
    (suffix : (projection (specSource src) x).suffix h c edges)
    (mem : ∀ e ∈ edges, e.2 ∈ n.children)
    {tail : Work} {b : Bool} (resume : Finds src x key tail b) :
    Finds src x key (.Children h c elements tail)
      (Full.Predicate.children (specSource src) xs elements edges || b) := by
  induction edges generalizing c with
  | nil =>
    unfold Finds
    rw [search_loop]
    apply WP.spec_bind (next_spec all node suffix)
    intro got edge
    cases edge
    exact resume
  | cons pair edges step =>
    unfold Finds
    rw [search_loop]
    apply WP.spec_bind (next_spec all node suffix)
    intro got edge
    cases edge with
    | @cons frame child role rest here hr later =>
      have continued := step later (fun e he => mem e (.tail _ he))
      have head := ih (mem (role, child) (.head _)) here continued
      simp only [selected_eq hr, Std.bind_ok, Full.Predicate.children, List.any_cons]
      cases role == (if elements then "elements" else "name") with
      | false =>
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact continued
      | true =>
        simp only [Bool.true_and, Bool.or_assoc, ↓reduceIte]
        exact head

private theorem visit_spec {h : Handle} {n : Full.Node}
    (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (read : key.Reads src xs)
    {tail : Work} {b : Bool} (resume : Finds src x key tail b) :
    Finds src x key (.Visit h tail) (Full.Predicate.binds (specSource src) xs n || b) := by
  have children (elements : Bool) :
      Finds src x key (.Children h initial elements tail)
        (Full.Predicate.children (specSource src) xs elements n.childRoles || b) := by
    refine children_spec all node read ?_ elements ((projection (specSource src) x).first node)
      ?_ resume
    · intro i m mem here ys ans next
      exact visit_spec all here read next
    · intro e he
      rw [← n.childRoles_map]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
  unfold Finds
  rw [search_loop, Full.Predicate.binds_eq]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (reserved_type_name.decoded_spec hdr src)
  intro got valid
  apply WP.spec_bind (check_keys.present_equal_spec (.some read) valid)
  rintro _ rfl
  simp only [Option.any_some, parameter_check.pattern_eq, parameter_check.element_eq, hdr.tag,
    Std.bind_ok]
  split
  · rw [release_eq, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl
  · split
    · exact children true
    · split
      · exact children false
      · exact resume
termination_by sizeOf n
decreasing_by exact Full.Node.child_lt mem

theorem binding_spec (all : Complete (specSource src) x) (read : key.Reads src xs)
    (node : At (specSource src) x h n) :
    binding src x key h ⦃ r => r = Full.bindsElement (specSource src) xs n ⦄ := by
  rw [binding, Full.Predicate.binding_eq]
  apply WP.spec_bind (roles.first_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = answer at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some k v present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [parameter_check.pattern_eq, hdr.tag, Std.bind_ok, Option.any_some]
    cases v.kind.bindingPattern with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      have stop : Finds src x key .End false := by rw [Finds, search_loop, WP.spec_ok]
      have result := visit_spec all present read stop
      rw [Bool.or_false] at result
      simp only [Bool.true_and, ↓reduceIte, search]
      exact result

end seedbed_typescript.check.predicate_walk
