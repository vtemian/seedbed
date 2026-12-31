import Proofs.CSS.Build
import Proofs.CSS.Dispatch
import Proofs.Lexical.StackOps
open Aeneas Aeneas.Std Result
open Proofs.Lexical.Stacks

namespace seedbed_css.parser

def specMark (m : CssMark) : Spec.CSS.Mark :=
  ⟨specBranch m.kind, m.start.val, m.first.val⟩

namespace CssBuild

def view (s : CssBuild) : Spec.CSS.Build :=
  ⟨(s.slots.val.take s.depth.val).reverse.map specMark, s.rows.val.map specRow⟩

structure Valid (s : CssBuild) : Prop where
  live : s.depth.val ≤ s.slots.val.length
  used : s.slots.val.length ≤ s.depth.val + s.rows.val.length

theorem Valid.depth {s : CssBuild} (h : Valid s) : s.view.pending.length = s.depth.val := by
  simp [view, Nat.min_eq_left h.live]

theorem Valid.count {s : CssBuild} (h : Valid s) :
    s.view.count = s.depth.val + s.rows.val.length := by
  rw [Spec.CSS.Build.count, h.depth]
  simp [view]

@[step]
theorem empty_spec : empty ⦃ r => Valid r ∧ r.view = Spec.CSS.Build.empty ⦄ := by
  rw [empty, WP.spec_ok]
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, rfl⟩

@[step]
theorem at_depth_spec (s : CssBuild) (offset : Usize) (h : Valid s) :
    at_depth s offset ⦃ r => specBranch r = s.view.atDepth offset.val ⦄ := by
  have fit := h.live
  unfold at_depth Spec.CSS.Build.atDepth
  split
  · rw [List.getElem?_eq_none (by rw [h.depth]; scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
  · have near : offset.val < s.view.pending.length := by rw [h.depth]; scalar_tac
    step as ⟨last, hl⟩
    step as ⟨i, hi⟩
    step as ⟨m, hm⟩
    dsimp only [view] at near ⊢
    rw [List.getElem?_eq_getElem near, hm, List.getElem_map, List.getElem_reverse, List.getElem_take]
    simp [specMark, Nat.min_eq_left fit, hi, hl]

@[step]
theorem begin_mark_spec (s : CssBuild) (kind : row.CssBranch) (start : Usize)
    (h : Valid s) (room : s.view.count < Usize.max) :
    begin_mark s kind start ⦃ r => Valid r ∧
      r.view = s.view.beginMark (specBranch kind) start.val ⦄ := by
  rw [h.count] at room
  obtain ⟨fit, used⟩ := h
  unfold begin_mark
  dsimp only
  split
  · have lt : s.depth.val < s.slots.val.length := by scalar_tac
    step as ⟨pair, _, hb⟩
    obtain ⟨_, back⟩ := pair
    simp only at hb
    subst hb
    step as ⟨i, hi⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hi] using (show s.depth.val + 1 ≤ s.slots.val.length from lt)
    · simp [hi]; scalar_tac
    · simp only [view, hi, alloc.vec.Vec.set_val_eq, take_set_rev _ _ _ lt,
        List.map_cons, Spec.CSS.Build.beginMark, List.length_map]
      rfl
  · have eq : s.depth.val = s.slots.val.length := by scalar_tac
    step as ⟨slots, hs⟩
    step as ⟨i, hi⟩
    refine ⟨⟨by simp [hs, hi, eq], by simp [hs, hi, eq]⟩, ?_⟩
    simp only [view, hi, hs, take_push_rev _ _ _ eq, List.map_cons,
      Spec.CSS.Build.beginMark, List.length_map]
    rfl

@[step]
theorem leaf_spec (s : CssBuild) (t : token.Token) (h : Valid s) (room : s.view.count < Usize.max) :
    leaf s t ⦃ r => Valid r ∧ r.view = s.view.leaf (specToken t) ⦄ := by
  rw [h.count] at room
  have used := h.used
  unfold leaf
  step as ⟨rows, hr⟩
  refine ⟨⟨h.live, ?_⟩, ?_⟩
  · simp [hr]; scalar_tac
  · simp only [view, hr, List.map_append, Spec.CSS.Build.leaf, List.length_map]
    rfl

private def finishKind (k : row.CssBranch) (block : Bool) :=
  if !block && specBranch k == .qualifiedRule then row.CssBranch.Invalid else k

private theorem finish_kind_eq (k : row.CssBranch) (block : Bool) :
    (if block then ok k else
      if specBranch k == specBranch .QualifiedRule then ok row.CssBranch.Invalid else ok k) =
      ok (finishKind k block) := by
  cases block <;> simp [finishKind, specBranch]
  split <;> rfl

private theorem finish_row (m : CssMark) (stop : Usize) (block : Bool) :
    specRow ⟨.Branch (finishKind m.kind block), m.start, stop, m.first⟩ =
      (specMark m).finish stop.val block := by
  unfold finishKind
  split <;> simp [specRow, specNodeKind, Spec.CSS.Mark.finish, specMark, *]
  rfl

@[step]
theorem end_mark_spec (s : CssBuild) (stop : Usize) (block : Bool)
    (h : Valid s) (room : s.view.count ≤ Usize.max) :
    end_mark s stop block ⦃ r => Valid r ∧ r.view = s.view.endMark stop.val block ⦄ := by
  rw [h.count] at room
  have fit := h.live
  have used := h.used
  unfold end_mark
  split
  next zero =>
    exact (WP.spec_ok _).mpr ⟨h, by simp [view, zero, Spec.CSS.Build.endMark]⟩
  next ne =>
    step as ⟨i, hi⟩
    have last : s.depth.val = i.val + 1 := by scalar_tac
    clear hi
    have lt : i.val < s.slots.val.length := by scalar_tac
    step as ⟨m, hm⟩
    simp only [dispatch.branch_eq, Std.bind_ok, finish_kind_eq]
    step as ⟨rows, hr⟩
    refine ⟨⟨lt.le, ?_⟩, ?_⟩
    · simp [hr]; scalar_tac
    · simp only [view, last, live_succ _ _ lt, ← hm, List.map_cons,
        Spec.CSS.Build.endMark, hr, List.map_append, List.map_nil, finish_row]

end CssBuild
end seedbed_css.parser
