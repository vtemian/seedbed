import Proofs.CSS.Number
import Spec.CSS.Prefixed
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem prefixedToken_name {src : Source} {p : Nat} {t : Token}
    (hit : prefixedToken src p = some t) :
    (peek src p).next < t.stop ∧ t.stop = runEnd src (peek src p).next .name := by
  simp only [prefixedToken] at hit
  split at hit
  · split at hit
    next longer =>
      cases hit
      exact ⟨longer, rfl⟩
    · contradiction
  split at hit
  · split at hit
    next ident =>
      cases hit
      exact ⟨(identifierRun_progress ident).1, rfl⟩
    · contradiction
  · contradiction

theorem prefixedToken_advances {src : Source} {p : Nat} {t : Token}
    (hit : prefixedToken src p = some t) : t.Advances src.length p := by
  have hp : p < src.length := by
    apply Nat.lt_of_not_ge
    intro he
    rw [prefixedToken, peek_end he] at hit
    contradiction
  obtain ⟨a, b⟩ := peek_progress hp
  obtain ⟨c, d⟩ := prefixedToken_name hit
  refine ⟨?_, Nat.lt_trans a c, d.symm ▸ (runEnd_bounds b .name).2, ?_⟩
  all_goals
    simp only [prefixedToken] at hit
    split_ifs at hit <;> cases hit <;> simp

end Spec.CSS

namespace seedbed_css.prefixed

@[step]
theorem prefixed_token_spec (src : Slice U8) (p : Usize) :
    prefixed_token src p ⦃ r => r.map specToken = Spec.CSS.prefixedToken (specSource src) p.val ⦄ := by
  unfold prefixed_token Spec.CSS.prefixedToken
  step as ⟨s, hs⟩
  have hash : s.value = 35#u32 ↔ s.value.val = 35 := u32_eq_iff _ _
  have atSign : s.value = 64#u32 ↔ s.value.val = 64 := u32_eq_iff _ _
  simp only [← hs, hash, atSign, show (specScalar s).value = s.value.val from rfl,
    show (specScalar s).next = s.next.val from rfl]
  split
  · step as ⟨q, hq⟩
    simp only [run.specRun] at hq
    rw [← hq]
    split
    next longer =>
      step as ⟨b, hb⟩
      rw [← hb]
      have h : s.next.val < q.val := longer
      cases b <;> simp [specToken, specKind, h]
    · simp_all
  split
  · step as ⟨b, hb⟩
    rw [← hb]
    split
    · step as ⟨q, hq⟩
      simp [specToken, specKind, hq, run.specRun]
    · simp
  · simp

end seedbed_css.prefixed
