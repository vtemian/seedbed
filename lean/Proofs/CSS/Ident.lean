import Proofs.CSS.Number
import Proofs.CSS.Quoted
import Proofs.CSS.Spelling
import Proofs.CSS.Url
import Spec.CSS.Ident
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem urlSpaces_step (src : Source) (p last : Nat) :
    urlSpaces src p last = match runPoint src p .spaces with
      | none => (last, p)
      | some s => urlSpaces src s.next p := by
  rw [urlSpaces]
  cases h : runPoint src p .spaces with
  | none => rfl
  | some s => simp [runPoint_progress h]

def LastSpace (src : Source) (start last p : Nat) : Prop :=
  (start = p ∧ last = p) ∨ ∃ s, runPoint src last .spaces = some s ∧ s.next = p

theorem urlSpaces_exact {src : Source} {start last p : Nat} (h : LastSpace src start last p) :
    let out := urlSpaces src p last
    last ≤ out.1 ∧ out.2 = runEnd src p .spaces ∧ LastSpace src start out.1 out.2 := by
  have hl : last ≤ p := by
    rcases h with ⟨_, rfl⟩ | ⟨s, hit, rfl⟩
    · exact Nat.le_refl _
    · exact (runPoint_progress hit).1.le
  rw [urlSpaces_step, runEnd_step]
  cases hit : runPoint src p .spaces with
  | none => exact ⟨Nat.le_refl _, rfl, h⟩
  | some s =>
    obtain ⟨lo, hi⟩ := runPoint_progress hit
    obtain ⟨a, b⟩ := urlSpaces_exact (show LastSpace src start p s.next from .inr ⟨s, hit, rfl⟩)
    exact ⟨Nat.le_trans hl a, b⟩
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

theorem urlForm_advances {src : Source} {start p : Nat} (lt : start < p) (le : p ≤ src.length) :
    (urlForm src start p).Advances src.length start := by
  obtain ⟨a, b, last⟩ := urlSpaces_exact (show LastSpace src p p p from .inl ⟨rfl, rfl⟩)
  have hi := (runEnd_bounds le .spaces).2
  rw [← b] at hi
  have mid : (urlSpaces src p p).1 ≤ (urlSpaces src p p).2 := by
    rcases last with ⟨_, eq⟩ | ⟨s, hit, eq⟩
    · exact eq.le
    · exact Nat.le_trans (runPoint_progress hit).1.le eq.le
  have lo := Nat.lt_of_lt_of_le lt a
  simp only [urlForm]
  split
  · exact ⟨rfl, lo, Nat.le_trans mid hi, by simp⟩
  · obtain ⟨u, v⟩ := urlTail_bounds hi
    refine ⟨rfl, Nat.lt_of_lt_of_le lo (Nat.le_trans mid u), v, ?_⟩
    simp only [unquotedUrl]
    split <;> simp

theorem identLike_advances {src : Source} {p : Nat} {t : Token}
    (hit : identLike src p = some t) : t.Advances src.length p := by
  simp only [identLike] at hit
  split at hit
  next ident =>
    obtain ⟨lo, hi⟩ := identifierRun_progress ident
    obtain ⟨a, b⟩ := peek_bounds hi
    have mid := Nat.lt_of_lt_of_le lo a
    split at hit
    · split at hit <;> cases hit
      · exact urlForm_advances mid b
      · exact ⟨rfl, mid, b, by simp⟩
    · cases hit
      exact ⟨rfl, lo, hi, by simp⟩
  · contradiction

end Spec.CSS

namespace seedbed_css.ident

@[step]
theorem url_form_loop_spec (src : Slice U8) (p last : Usize) :
    url_form_loop src p last ⦃ r => (r.2.val, r.1.val) =
      Spec.CSS.urlSpaces (specSource src) p.val last.val ⦄ := by
  unfold url_form_loop
  step as ⟨o, ho⟩
  simp only [run.specRun] at ho
  rw [Spec.CSS.urlSpaces_step, ← ho]
  cases o with
  | none => simp
  | some s =>
    have h : Spec.CSS.runPoint (specSource src) p.val .spaces = some (specScalar s) := ho.symm
    obtain ⟨lo, hi⟩ := Spec.CSS.runPoint_progress h
    exact url_form_loop_spec src s.next p
termination_by (specSource src).length - p.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

@[step]
theorem url_form_spec (src : Slice U8) (start p : Usize) :
    url_form src start p ⦃ r => specToken r = Spec.CSS.urlForm (specSource src) start.val p.val ⦄ := by
  unfold url_form Spec.CSS.urlForm
  step as ⟨q, last, hq⟩
  step as ⟨s, hs⟩
  step as ⟨b, hb⟩
  simp only [← hq, ← hs, specScalar, ← hb]
  split
  · simp [specToken, specKind]
  · step as ⟨k, stop, h⟩
    simp [specToken, ← h]

@[step]
theorem ident_like_spec (src : Slice U8) (p : Usize) :
    ident_like src p ⦃ r => r.map specToken = Spec.CSS.identLike (specSource src) p.val ⦄ := by
  unfold ident_like Spec.CSS.identLike
  step as ⟨b, hb⟩
  rw [← hb]
  split
  · step as ⟨q, hq⟩
    step as ⟨s, hs⟩
    simp only [run.specRun] at hq
    have openParen : s.value = 40#u32 ↔ s.value.val = 40 := u32_eq_iff _ _
    simp only [← hq, ← hs, specScalar, openParen]
    split
    · simp only [lift, Std.bind_ok]
      step as ⟨url, hu⟩
      change url = Spec.CSS.nameMatches (specSource src) p.val q.val [117, 114, 108] at hu
      rw [← hu]
      split
      · step as ⟨t, ht⟩
        simp [ht]
      · simp [specToken, specKind]
    · simp [specToken, specKind]
  · simp

end seedbed_css.ident
