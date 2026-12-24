import Proofs.TypeScript.Parser.FullCheckPayload
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile}

def Picked (src : Source) (x : SourceFile) (i : Usize)
    (xs : List Full.Node) (r : Option Handle) : Prop :=
  Child src x r xs[i.val]? ∧ (∀ h, r = some h → i.val < Usize.max)

theorem member_spec {xs : Items} {ns : Initial.Items Full.Node} (good : Many src x xs ns)
    (i : Usize) :
    member xs i ⦃ r => Picked src x i ns.values r ⦄ := by
  unfold member
  dsimp only
  split
  · have lt : i.val < xs.values.val.length := by scalar_tac
    step as ⟨id, found⟩
    refine ⟨?_, fun _ _ => by scalar_tac⟩
    have rel := good.index i.val
    rw [List.getElem?_eq_getElem lt, Option.map_some, ← found] at rel
    exact rel
  · have past : xs.values.val.length ≤ i.val := by scalar_tac
    rw [WP.spec_ok]
    have rel := good.index i.val
    rw [List.getElem?_eq_none past, Option.map_none] at rel
    exact ⟨rel, fun _ h => nomatch h⟩

private theorem skipped (i : Usize) : Picked src x i [] none := by
  unfold Picked
  rw [List.getElem?_nil]
  exact ⟨.none, fun _ h => nomatch h⟩

theorem element_spec {value : Value} {v : Payload} (good : DataRel src x value v) (i : Usize) :
    element value i ⦃ r => Picked src x i v.children r ⦄ := by
  cases good with
  | singleton rep last =>
    dsimp only [element]
    split
    · rw [WP.spec_ok, Picked, show i.val = 0 by scalar_tac]
      exact ⟨.some rep, fun _ _ => by scalar_tac⟩
    · rw [WP.spec_ok, Picked, List.getElem?_eq_none]
      · exact ⟨.none, fun _ h => nomatch h⟩
      simp [Payload.children, Full.arrowSingleton]
      scalar_tac
  | @ambient xs vs rel =>
    unfold element
    dsimp only
    have relIndex := rel.index i.val
    split
    · have lt : i.val < xs.values.val.length := by scalar_tac
      step as ⟨id, found⟩
      rw [List.getElem?_eq_getElem lt, Option.map_some, ← found] at relIndex
      refine ⟨?_, fun _ _ => by scalar_tac⟩
      simp only [Payload.children, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.getElem?_map]
      generalize vs.values[i.val]? = result at relIndex ⊢
      cases relIndex with
      | some rep =>
        cases rep with
        | arena means => exact .some (.ambient means)
    · have past : xs.values.val.length ≤ i.val := by scalar_tac
      rw [List.getElem?_eq_none past, Option.map_none] at relIndex
      rw [WP.spec_ok, Picked]
      simp only [Payload.children, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.getElem?_map]
      generalize vs.values[i.val]? = result at relIndex ⊢
      cases relIndex
      exact ⟨.none, fun _ h => nomatch h⟩
  | one child =>
    dsimp only [element]
    split
    · have eq : i.val = 0 := by scalar_tac
      rw [WP.spec_ok, Picked, eq]
      cases child with
      | none => exact ⟨.none, fun _ _ => by scalar_tac⟩
      | some rep => exact ⟨.some rep, fun _ _ => by scalar_tac⟩
    · have pos : 0 < i.val := by scalar_tac
      rw [WP.spec_ok, Picked, List.getElem?_eq_none]
      · exact ⟨.none, fun _ h => nomatch h⟩
      cases child <;> simp [Payload.children]
      scalar_tac
  | many good => simpa [element, Payload.children] using member_spec good i
  | absent | token | flag | derived => exact (WP.spec_ok _).mpr (skipped i)

private theorem in_list {α : Type} {xs : List α} {i : Nat} {n : α}
    (h : xs[i]? = some n) : n ∈ xs := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem hi

theorem field_child {n child : Full.Node} {c : Cell} {slot item : Nat}
    (read : (fields n)[slot]? = some c)
    (picked : c.value.children[item]? = some child) : (c.role, child) ∈ n.childRoles := by
  rw [← fields_order]
  apply List.mem_flatMap.mpr
  refine ⟨c, in_list read, ?_⟩
  exact List.mem_map.mpr ⟨child, in_list picked, rfl⟩

end seedbed_typescript.parser.full.check_view
