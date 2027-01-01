import Proofs.PHP.Boundaries
import Proofs.PHP.Whitespace
import Spec.PHP.Full.Ampersand
open Aeneas Aeneas.Std Result

namespace seedbed_php.lookahead

open Spec.PHP.Full

def specStates (q : States) : Gap.States :=
  ⟨q.ready, q.hash, q.slash, q.bodies.line, q.bodies.block, q.bodies.star⟩

@[step]
theorem initial_spec : initial ⦃ r => specStates r = Gap.initial ⦄ := by
  simp [initial, specStates, Gap.initial]

@[step]
theorem live_spec (q : States) : live q ⦃ r => r = Gap.live (specStates q) ⦄ := by
  simp [live, Gap.live, specStates]

@[step]
theorem advance_spec (q : States) (b : U8) :
    advance q b ⦃ r => specStates r = Gap.advance (specStates q) b.val ⦄ := by
  have eq : ∀ a b : U8, a = b ↔ a.val = b.val :=
    fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  unfold advance
  step as ⟨ws, hws⟩
  simp [specStates, Gap.advance, Gap.eol, hws]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply Bool.eq_iff_iff.mpr; simp [eq]

@[step]
theorem variable_follows_spec (src : Slice U8) (pos : Usize) :
    variable_follows src pos ⦃ r => r = Lookahead.follows .amp ((specSource src).drop pos.val) ⦄ := by
  unfold variable_follows
  repeat' step as ⟨b, hb⟩
  simp [Lookahead.amp_bytes, *]

theorem after_ampersand_loop_spec (src : Slice U8) (pos : Usize) (q : States) :
    after_ampersand_loop src pos q ⦃ r =>
      r.val = Lookahead.ampKind (specStates q) pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold after_ampersand_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨active, ha⟩
    cases active
    · simp [Lookahead.amp_dead ha.symm]
    rw [List.drop_eq_getElem_cons hp, Lookahead.amp_cons]
    have ready : (specStates q).ready = q.ready := rfl
    rw [ready]
    simp only [ite_true]
    cases q.ready
    case' true =>
      simp only [ite_true, Bool.true_and]
      step as ⟨hit, hh⟩
      rw [List.drop_eq_getElem_cons hp] at hh
      rw [← hh]
      cases hit
      case true => simp
    all_goals
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      step as ⟨b, hb⟩
      step as ⟨state, hs⟩
      step as ⟨next, hn⟩
      have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
      rw [byte, ← hs, ← show next.val = pos.val + 1 by scalar_tac]
      exact after_ampersand_loop_spec src next state
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [List.drop_eq_nil_of_le hp, Lookahead.ampKind, Lookahead.best]
termination_by (specSource src).length - pos.val
decreasing_by all_goals scalar_tac

@[step]
theorem after_ampersand_spec (src : Slice U8) (pos : Usize) :
    after_ampersand src pos ⦃ r =>
      (r.val, pos.val) = Lookahead.read .amp pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold after_ampersand
  step as ⟨q, hq⟩
  apply WP.spec_mono (after_ampersand_loop_spec src pos q)
  intro r hr
  rw [hr, hq, Lookahead.amp_read]

end seedbed_php.lookahead
