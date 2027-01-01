import Proofs.PHP.Labels
import Proofs.PHP.Lookahead
import Proofs.PHP.Visibility
open Aeneas Aeneas.Std Result

namespace seedbed_php.lookahead

open Spec.PHP.Full

@[step]
theorem word_follows_spec (src : Slice U8) (pos : Usize) (fromWord : Bool) :
    word_follows src pos fromWord ⦃ r =>
      r = Lookahead.follows (if fromWord then .fromWord else .enumName)
        ((specSource src).drop pos.val) ⦄ := by
  unfold word_follows
  cases fromWord
  · simp only [Bool.false_eq_true, ite_false, Lookahead.follows]
    step as ⟨o, ho⟩
    unfold Spec.PHP.readByte at ho
    rw [List.head?_drop, ← ho]
    cases o with
    | none => simp
    | some b =>
      step as ⟨start, h⟩
      simp [h]
  simp only [ite_true, lift, bind_ok, Lookahead.follows]
  step as ⟨hit, h⟩
  change hit = Lookahead.starts ((specSource src).drop pos.val) [102, 114, 111, 109] at h
  rw [← h]
  cases hit
  · simp
  have room : 4 ≤ ((specSource src).drop pos.val).length := Lookahead.starts_length h.symm
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at room
  have enough : pos.val + 4 ≤ src.length := by scalar_tac
  simp only [ite_true, Bool.true_and]
  step as ⟨next, hn⟩
  step as ⟨o, ho⟩
  unfold Spec.PHP.readByte at ho
  rw [List.getElem?_drop, ← show next.val = pos.val + 4 by scalar_tac, ← ho]
  cases o with
  | none => simp
  | some b =>
    step as ⟨part, hp⟩
    simp [hp]

theorem last_word_loop_spec (src : Slice U8) (pos : Usize) (fromWord : Bool)
    (q : States) (allow : Bool) (found : Option Usize) :
    last_word_loop src pos fromWord q allow found ⦃ r =>
      r.map (·.val) = Lookahead.scan (if fromWord then .fromWord else .enumName)
        (specStates q) allow pos.val (found.map (·.val)) ((specSource src).drop pos.val) ⦄ := by
  have len : (specSource src).length = src.length := by simp [specSource]
  unfold last_word_loop
  dsimp only
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨active, ha⟩
    rw [List.drop_eq_getElem_cons hp, Lookahead.scan, ← ha]
    cases active
    · simp
    rw [show (specStates q).ready = q.ready from rfl]
    simp only [ite_true]
    cases (q.ready && allow)
    case' true =>
      simp only [ite_true, Bool.true_and]
      step as ⟨hit, hh⟩
      rw [List.drop_eq_getElem_cons hp] at hh
      rw [← hh]
      cases hit
    all_goals
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, ite_true, bind_ok]
      step as ⟨b, hb⟩
      step as ⟨state, hs⟩
      step as ⟨next, hn⟩
      have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
      rw [byte, ← hs, ← show next.val = pos.val + 1 from hn]
      exact last_word_loop_spec src next fromWord state true _
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [List.drop_eq_nil_of_le hp, Lookahead.scan]
termination_by (specSource src).length - pos.val
decreasing_by
  all_goals
    apply Nat.sub_lt_sub_left hp
    exact hn.symm ▸ Nat.lt_succ_self _

@[step]
theorem last_word_spec (src : Slice U8) (pos : Usize) (fromWord : Bool) :
    last_word src pos fromWord ⦃ r =>
      r.map (·.val) = Lookahead.find (if fromWord then .fromWord else .enumName)
        pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold last_word
  step as ⟨q, hq⟩
  apply WP.spec_mono (last_word_loop_spec src pos fromWord q false none)
  intro r hr
  rw [hr, hq]
  cases fromWord <;> rfl

@[step]
theorem after_yield_spec (src : Slice U8) (pos : Usize) :
    after_yield src pos ⦃ r =>
      (r.1.val, r.2.val) = Lookahead.read .fromWord pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold after_yield
  step as ⟨o, ho⟩
  simp only [ite_true] at ho
  rw [Lookahead.read.eq_def, ← ho]
  cases o with
  | none => simp
  | some start =>
    obtain ⟨lo, hi⟩ := Lookahead.from_bounds (i := start.val) ho.symm
    rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at hi
    have room : start.val + 4 ≤ src.length := by scalar_tac
    step as ⟨stop, hs⟩
    simp [hs]

@[step]
theorem after_enum_spec (src : Slice U8) (pos : Usize) :
    after_enum src pos ⦃ r =>
      (r.val, pos.val) = Lookahead.read .enumName pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold after_enum
  step as ⟨o, ho⟩
  simp only [Bool.false_eq_true, ite_false] at ho
  rw [Lookahead.read.eq_def, ← ho]
  cases o with
  | none => simp
  | some start =>
    have lo := (Lookahead.best_sound (i := start.val)
      (Lookahead.find_eq.symm.trans ho.symm)).bounds.1
    simp only [lift, bind_ok, Option.map_some, Lookahead.excluded, List.drop_drop, Nat.add_sub_of_le lo]
    step as ⟨ext, he⟩
    step as ⟨impl, hi⟩
    change ext = Lookahead.starts ((specSource src).drop start.val) (Keyword.bytes "extends") at he
    change impl = Lookahead.starts ((specSource src).drop start.val) (Keyword.bytes "implements") at hi
    rw [← he, ← hi]
    split <;> simp

end seedbed_php.lookahead
