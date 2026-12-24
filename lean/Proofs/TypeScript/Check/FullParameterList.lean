import Proofs.TypeScript.Check.FullParameterAction
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

private def walk (x : SourceFile) (h : Handle) (slot : Usize) (m : ListMeta) :
    ListLoop Bool (Option Issue) where
  run i seen := scan_loop i x h slot m seen
  done _ _ := ok none
  body i seen p := do
    let j ← i + 1#usize
    let action ← consider x p m seen (decide (j < m.count))
    match action with
    | .Stop report => ok report
    | .More next => scan_loop j x h slot m next

private theorem walk_eq (x : SourceFile) (h : Handle) (slot : Usize) (m : ListMeta) :
    (walk x h slot m).Unroll x h slot := by
  intro i seen
  simp only [walk]
  rw [scan_loop]
  rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {m : ListMeta} {xs : Initial.Items Full.Node} {slot : Usize}

private def pending (m : ListMeta) (xs : Initial.Items Full.Node)
    (i : Usize) (seen : Bool) (ps : List Full.Node) : Prop :=
  i.val + ps.length = m.count.val ∧
    Full.parameterListIssue xs seen ps = Full.parameterListIssue xs false xs.values

private theorem step_spec (all : Complete src x) (ok : ListRel m xs) :
    (walk x h slot m).Step src x (pending m xs)
      (fun r => Found r (Full.parameterListIssue xs false xs.values)) := by
  intro i seen p v vs inv present room resume
  obtain ⟨len, eq⟩ := inv
  rw [List.length_cons] at len
  rw [Full.Signatures.unroll] at eq
  simp only [walk]
  step as ⟨j, hj⟩
  have more : decide (j < m.count) = !vs.isEmpty := by
    cases vs <;> simp only [List.isEmpty, List.length_nil, List.length_cons, Bool.not_false,
      Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> scalar_tac
  rw [more]
  apply WP.spec_bind (consider_spec all present ok seen (!vs.isEmpty))
  intro action rel
  generalize Full.Signatures.consider xs v seen (!vs.isEmpty) = result at rel eq
  cases rel with
  | stop good =>
    rw [← eq]
    exact (WP.spec_ok _).mpr good
  | more next => exact resume j next hj ⟨by scalar_tac, eq⟩

theorem scan_spec (all : Complete src x) (incoming : At src x h n)
    (atSlot : n.kind.layout[slot.val]? = some (.many "parameters"))
    (children : n.childrenAt "parameters" = xs.values)
    (ok : ListRel m xs) :
    scan x h slot m ⦃ r => Found r (Full.parameterListIssue xs false xs.values) ⦄ := by
  have position : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "parameters" := by
    rw [List.getElem?_map, atSlot]
    rfl
  rw [scan]
  apply ListLoop.correct (walk x h slot m) all incoming position (walk_eq x h slot m)
    (pending m xs) (fun r => Found r (Full.parameterListIssue xs false xs.values)) _
    (step_spec all ok) 0#usize false
  · rw [children]
    exact ⟨by simpa using ok.count.symm, rfl⟩
  · rintro i seen ⟨_, eq⟩
    rw [← eq, Full.parameterListIssue]
    exact (WP.spec_ok _).mpr .none

end seedbed_typescript.check.parameter_check
