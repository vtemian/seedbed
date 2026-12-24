import Spec.TypeScript.Rank
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial

theorem eval_settled {d : Ranks} {Out owner α} {g : Grammar Out} {src : Source} {call : Call Out}
    {entry p : Nat} {after : Bool}
    (hr : ∀ s c q, (g s).isSome = true → entry ≤ q → q ≤ src.length →
      (entry < q ∨ d.rank s < d.rank owner) → Settled src.length q (d.strict s) (call s c q))
    (ctx : Context) (e : Form Out owner α) (hg : guarded d g after e = true)
    (hle : entry ≤ p) (hp : p ≤ src.length) (ha : after = true → entry < p) :
    Settled src.length p (advances d e) (eval src call ctx p e) := by
  induction e generalizing ctx p after <;> rw [advances, eval] <;> rw [guarded] at hg
  case here | context | source => exact ⟨Nat.le_refl _, hp, by simp⟩
  case peek | numberAhead | stringAhead | malformedToken => split <;> simp [Settled, hp]
  case tok | name =>
    split
    · trivial
    next t hs =>
      split
      next h =>
        have ht := scan_progress hs h.2
        try split; · trivial
        exact ⟨Nat.le_of_lt ht.1, ht.2, fun _ => ht.1⟩
      · trivial
  case ref s =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    exact hr s ctx p hg.1 hle hp (hg.2.imp_left ha)
  case within scope _ ih => exact ih (ctx.enter scope) hg hle hp ha
  case many a ih | through _ a ih =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hg
    first
    | apply gather_settled _ hp (Nat.lt_succ_self _)
    | apply gatherThrough_settled _ hp (Nat.lt_succ_self _)
    intro q hq hlen
    rw [← hx]
    exact ih ctx hy (Nat.le_trans hle hq) hlen (fun h => Nat.lt_of_lt_of_le (ha h) hq)
  case seq a b ia ib =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hg
    have hu := ia ctx hx hle hp ha
    split
    next reason h => rw [h] at hu; cases reason <;> exact hu
    next value q xs h =>
      rw [h] at hu
      have ht : (after || advances d a) = true → entry < q := by
        intro he
        rcases Bool.or_eq_true_iff.mp he with he | he
        · exact Nat.lt_of_lt_of_le (ha he) hu.1
        · exact Nat.lt_of_le_of_lt hle (hu.2.2 he)
      have hv := ib ctx hy (Nat.le_trans hle hu.1) hu.2.1 ht
      split
      next reason h' => rw [h'] at hv; cases reason <;> exact hv
      next y last ys h' =>
        rw [h'] at hv
        refine ⟨Nat.le_trans hu.1 hv.1, hv.2.1, ?_⟩
        intro he
        rcases Bool.or_eq_true_iff.mp he with he | he
        · exact Nat.lt_of_lt_of_le (hu.2.2 he) hv.1
        · exact Nat.lt_of_le_of_lt hu.1 (hv.2.2 he)
  case scopedSeq scope a b ia ib =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hg
    have hu := ia ctx hx hle hp ha
    split
    next reason h => rw [h] at hu; cases reason <;> exact hu
    next value q xs h =>
      rw [h] at hu
      have ht : (after || advances d a) = true → entry < q := by
        intro he
        rcases Bool.or_eq_true_iff.mp he with he | he
        · exact Nat.lt_of_lt_of_le (ha he) hu.1
        · exact Nat.lt_of_le_of_lt hle (hu.2.2 he)
      have hv := ib (ctx.enter (scope value)) hy (Nat.le_trans hle hu.1) hu.2.1 ht
      split
      next reason h' => rw [h'] at hv; cases reason <;> exact hv
      next y last ys h' =>
        rw [h'] at hv
        refine ⟨Nat.le_trans hu.1 hv.1, hv.2.1, ?_⟩
        intro he
        rcases Bool.or_eq_true_iff.mp he with he | he
        · exact Nat.lt_of_lt_of_le (hu.2.2 he) hv.1
        · exact Nat.lt_of_le_of_lt hu.1 (hv.2.2 he)
  case suffix _ a b ia ib =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hg
    have hu := ia ctx hx hle hp ha
    split
    next reason h => rw [h] at hu; cases reason <;> exact hu
    next value q xs h =>
      rw [h] at hu
      split
      · have ht : (after || advances d a) = true → entry < q := by
          intro he
          rcases Bool.or_eq_true_iff.mp he with he | he
          · exact Nat.lt_of_lt_of_le (ha he) hu.1
          · exact Nat.lt_of_le_of_lt hle (hu.2.2 he)
        have hv := ib ctx hy (Nat.le_trans hle hu.1) hu.2.1 ht
        cases he : eval src call ctx q b with
        | fail reason => rw [he] at hv; cases reason <;> first | exact hu | exact hv
        | hit =>
          rw [he] at hv
          exact ⟨Nat.le_trans hu.1 hv.1, hv.2.1, fun h => Nat.lt_of_lt_of_le (hu.2.2 h) hv.1⟩
      · exact hu
  case choice a b ia ib =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hg
    split
    · exact (ib ctx hy hle hp ha).weaken (fun h => (Bool.and_eq_true_iff.mp h).2)
    · exact (ia ctx hx hle hp ha).weaken (fun h => (Bool.and_eq_true_iff.mp h).1)
  case tag name a ih =>
    split
    · have h := ih ctx hg hle hp ha
      cases he : eval src call ctx p a with
      | fail reason => rw [he] at h; cases reason <;> exact h
      | hit => rw [he] at h; exact h
    · trivial
  case guard f a ih | validate f a ih =>
    have h := ih ctx hg hle hp ha
    cases he : eval src call ctx p a with
    | fail reason => rw [he] at h; cases reason <;> exact h
    | hit => rw [he] at h; simp only; split <;> first | exact h | trivial
  case look a ih | observe a ih =>
    have h := ih ctx hg hle hp ha
    cases he : eval src call ctx p a with
    | fail reason => rw [he] at h; cases reason <;> exact h
    | hit => exact ⟨Nat.le_refl _, hp, by simp⟩
  all_goals
    rename_i a ih
    have h := ih ctx hg hle hp ha
    cases he : eval src call ctx p a with
    | fail reason => rw [he] at h; cases reason <;> exact h
    | hit => rw [he] at h; exact h

end Spec.TypeScript.Initial
