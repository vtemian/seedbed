import Proofs.CheckComplexGrow
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem fresh_marks_loop_eq :
    ∀ (n : Nat) (count : Usize) (marks : alloc.vec.Vec Bool) (index : Usize),
    count.val - index.val = n → marks.val = List.replicate index.val false →
    index.val ≤ count.val →
    check.fresh_marks_loop count marks index ⦃ r => r.val = List.replicate count.val false ⦄ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro count marks index hn hm hi
  unfold check.fresh_marks_loop
  split
  next hlt =>
    have hl : marks.val.length = index.val := by simp [hm]
    step as ⟨m1, hm1⟩
    step as ⟨i1, hi1⟩
    step with ih _ (by scalar_tac) count m1 i1 rfl (by rw [hm1, hm, hi1, List.replicate_succ'])
      (by scalar_tac) as ⟨r, hr⟩
    exact hr
  next hge =>
    have : index.val = count.val := by scalar_tac
    simp [hm, this]

theorem fresh_marks_eq (count : Usize) :
    check.fresh_marks count ⦃ v => v.val = List.replicate count.val false ⦄ := by
  unfold check.fresh_marks
  step with fresh_marks_loop_eq _ count (alloc.vec.Vec.new Bool) 0#usize rfl (by simp) (by simp)
    as ⟨r, hr⟩
  exact hr

theorem grow_marks_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (hH : ∃ k n, meaning (treeView arena) k arena.root = some n) (marks : Slice Bool)
    (hlen : marks.val.length = arena.nodes.val.length)
    (hRS : RS (treeView arena) arena.root marks.val) :
    check.grow_marks source arena marks ⦃ ra =>
      GrowPost (treeView arena) arena.root (specSrc source) marks.val ra.1 ra.2.val ⦄ := by
  unfold check.grow_marks
  step with count_marked_eq marks as ⟨before, hb⟩
  step with grow_loop_eq h32 source arena hH _ marks before true rfl hb hlen hRS (by simp)
    as ⟨ra, hpost⟩
  exact hpost

theorem reach_marked {v : View} {src : List Nat} {root : tree.NodeId} {m : List Bool}
    (hc : Closed v src m) (hroot : m[root.val]? = some true) :
    ∀ x, Rch v root x → m[x.val]? = some true := by
  intro x hx
  induction hx with
  | refl => exact hroot
  | @tail b c _ hstep ih =>
    exact (hc b.val ih b rfl).1 c hstep

theorem has_pattern_loop_eq (arena : tree.Tree) (index : Usize) :
    check.has_pattern_loop arena index ⦃ r => r = false →
      ∀ (i : Nat) (nd : tree.Node), index.val ≤ i → arena.nodes.val[i]? = some nd →
        ∀ p, nd.kind ≠ .Pattern p ⦄ := by
  unfold check.has_pattern_loop
  dsimp only
  split
  next hlt =>
    step with kind_at_index_eq arena index as ⟨o, ho⟩
    have next_index (hn : ∀ p, o ≠ some (.Pattern p)) :
        (do
          let i1 ← index + 1#usize
          check.has_pattern_loop arena i1) ⦃ r => r = false →
            ∀ (i : Nat) (nd : tree.Node), index.val ≤ i → arena.nodes.val[i]? = some nd →
              ∀ p, nd.kind ≠ .Pattern p ⦄ := by
      step as ⟨i1, hi1⟩
      refine WP.spec_mono (has_pattern_loop_eq arena i1) ?_
      intro r hr hf i nd hi hnd p
      by_cases h : index.val = i
      · subst i
        rw [hnd, Option.map_some] at ho
        intro he
        exact hn p (by rw [ho, he])
      · exact hr hf i nd (by scalar_tac) hnd p
    cases o with
    | none => exact next_index (by simp)
    | some k => cases k <;> first | exact next_index (by simp) | simp
  next hge =>
    simp only [WP.spec_ok]
    intro _ i nd hi hnd
    have hg : arena.nodes.val.length ≤ index.val := by simpa using hge
    rw [List.getElem?_eq_none (by scalar_tac)] at hnd
    cases hnd
termination_by arena.nodes.val.length - index.val
decreasing_by scalar_decr_tac

theorem no_complex_part (source : Slice U8) (arena : tree.Tree) (ns : List Spec.Node)
    (hm : Means (treeView arena) arena.root (.module ns))
    (h : ∀ (i : Nat) (nd : tree.Node), (0#usize).val ≤ i → arena.nodes.val[i]? = some nd →
      ∀ p, nd.kind ≠ .Pattern p) :
    ¬ Spec.complexPart (specSrc source) (.module ns) := by
  obtain ⟨k, hk⟩ := hm
  intro hb
  obtain ⟨id, _, j, n, hmean, hbad⟩ := (bad_iff (treeView arena) (specSrc source) k arena.root _ hk).1 hb
  cases j with
  | zero => simp [meaning] at hmean
  | succ j =>
    obtain ⟨nd, hn, _⟩ := lists_ok _ j id n hmean
    have hp := h id.val nd (by simp) hn
    rw [selfBad_false hmean hn (fun _ => hp _) (fun _ _ _ => hp _)] at hbad
    cases hbad

theorem check_complex_parts_correct (h32 : U32.max < Usize.max) (source : Slice U8)
    (arena : tree.Tree) (ns : List Spec.Node)
    (hm : Means (treeView arena) arena.root (.module ns)) :
    check.check_complex_parts source arena ⦃ r =>
      CheckResult (Spec.complexPart (specSrc source) (.module ns)) r ⦄ := by
  obtain ⟨k, hk⟩ := hm
  have hH : ∃ k n, meaning (treeView arena) k arena.root = some n := ⟨k, _, hk⟩
  have hrl : arena.root.val < arena.nodes.val.length := meaning_lt hk
  unfold check.check_complex_parts check.has_pattern
  step with has_pattern_loop_eq arena 0#usize as ⟨b, hb⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact CheckResult.ok (no_complex_part source arena ns ⟨k, hk⟩ (hb rfl))
  simp only [↓reduceIte]
  step with fresh_marks_eq as ⟨marks, hmarks⟩
  step with widen_spec h32 as ⟨root, hroot⟩
  have hl : marks.val.length = arena.nodes.val.length := by simp [hmarks]
  split
  next hge =>
    exfalso
    have : marks.val.length ≤ root.val := by
      have := hge
      simp [alloc.vec.Vec.len] at this
      scalar_tac
    scalar_tac
  next hlt =>
    have hlt' : root.val < marks.val.length := by
      have := hlt
      simp [alloc.vec.Vec.len] at this
      scalar_tac
    step as ⟨x, back, hx, hback⟩
    subst hback
    simp only [lift, alloc.vec.Vec.deref_mut]
    have hm0 : (marks.set root true).slice.val = marks.val.set root.val true := by
      have := alloc.vec.Vec.set_val_eq marks root true
      exact this
    have hrootv : root.val = arena.root.val := hroot
    have hlen' : (marks.set root true).slice.val.length = arena.nodes.val.length := by
      rw [hm0, List.length_set, hl]
    have hRS' : RS (treeView arena) arena.root (marks.set root true).slice.val := by
      intro i hi
      rw [hm0, List.getElem?_set] at hi
      by_cases hir : root.val = i
      · exact ⟨arena.root, by rw [← hir, hrootv], Relation.ReflTransGen.refl⟩
      · simp [hir, hmarks, List.getElem?_replicate] at hi
    step with grow_marks_eq h32 source arena hH (marks.set root true).slice hlen' hRS'
      as ⟨r, m', hpost⟩
    obtain ⟨hmono, hrs, hok, herr⟩ := hpost
    have hroot' : m'.val[arena.root.val]? = some true := by
      apply hmono.2
      simp [hm0, ← hrootv, hlt']
    have hbad := bad_iff (treeView arena) (specSrc source) k arena.root _ hk
    unfold Spec.complexPart
    rcases r with u | e
    · cases u
      apply CheckResult.ok
      intro hb
      obtain ⟨x, hx, hs⟩ := hbad.1 hb
      have hmx := reach_marked (hok rfl) hroot' x hx
      exact ((hok rfl) x.val hmx x rfl).2 hs
    · obtain ⟨h1, id, h2, h3⟩ := herr e rfl
      exact CheckResult.err (hbad.2 ⟨id, h2, h3⟩) e h1

end seedbed_python.checkpass
