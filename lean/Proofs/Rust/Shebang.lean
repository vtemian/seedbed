import Proofs.Rust.Trivia
import Spec.Rust.Shebang
open Aeneas Aeneas.Std Result

namespace Spec.Rust

private theorem bracket_stop {src : Source} {pos : Nat} (h : src[pos]? = some 91) :
    triviaStep src pos = pos := by
  have hw : whitespaceEnd src pos = pos := by
    have hd : Lexical.decode (src.drop pos) = some (91, 1) := by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.drop_eq_getElem_cons hl, he]
      exact Lexical.decode_ascii _ _ (by decide)
    unfold whitespaceEnd spaceBytes
    rw [Lexical.characters_of_decode _ _ _ hd]
    simp [whitespace]
  simp [triviaStep, hw, lineComment, blockComment, afterPair, h]

theorem attributeBracket_iff (src : Source) (pos : Nat) :
    src[triviaEnd src pos]? = some 91 ↔
      ∃ i, TriviaPrefix src pos i ∧ src[i]? = some 91 := by
  refine ⟨fun h => ⟨_, (triviaEnd_complete _ _).1, h⟩, ?_⟩
  rintro ⟨i, run, hb⟩
  induction run with
  | empty => rw [triviaEnd_step, ite_eq_left (bracket_stop hb), hb]
  | cons he hp _ ih =>
    rw [triviaEnd_step, he, ite_eq_right hp.ne']
    exact ih hb

theorem lineEnd_plain (src : Source) (pos : Nat) :
    lineEnd src pos false =
      .ok (pos + ((normalize (src.drop pos)).takeWhile (· != 10)).length) := by
  simp [lineEnd]

theorem shebangEnd_hit {src : Source} {start : Nat}
    (ho : src[start]? = some 35 ∧ src[start + 1]? = some 33)
    (ha : ¬∃ i, TriviaPrefix src (start + 2) i ∧ src[i]? = some 91) :
    start + 2 ≤ shebangEnd src start ∧ shebangEnd src start ≤ src.length ∧
      ∃ last, LineBoundary src false (start + 2) (.ok last) ∧
        ((last = src.length ∧ shebangEnd src start = last) ∨
         normalizedByte src last = some ⟨10, shebangEnd src start⟩) := by
  have he := (attributeBracket_iff src (start + 2)).not.mpr ha
  obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp ho.2
  have h := lineEnd_iff.mp (lineEnd_plain src (start + 2))
  obtain ⟨lower, upper⟩ := h.bounds hl
  have hit : src[start]? = some 35 ∧ src[start + 1]? = some 33 ∧
      src[triviaEnd src (start + 2)]? ≠ some 91 := ⟨ho.1, ho.2, he⟩
  simp only [shebangEnd, ite_eq_left hit]
  rcases h.terminator hl with eof | ⟨next, lf⟩
  · rw [(normalizedByte_none _ _).mpr eof.ge]
    exact ⟨lower, upper, _, h, .inl ⟨eof, rfl⟩⟩
  · rw [lf]
    have hp := normalizedByte_progress lf
    exact ⟨Nat.le_trans lower hp.1.le, hp.2, _, h, .inr lf⟩

theorem shebangEnd_miss (src : Source) (start : Nat) :
    shebangEnd src start = start ↔
      ¬(src[start]? = some 35 ∧ src[start + 1]? = some 33 ∧
        ¬∃ i, TriviaPrefix src (start + 2) i ∧ src[i]? = some 91) := by
  constructor
  · rintro h ⟨h1, h2, ha⟩
    have lo := (shebangEnd_hit ⟨h1, h2⟩ ha).1
    scalar_tac
  · intro hm
    rw [← attributeBracket_iff] at hm
    exact ite_eq_right hm

theorem sourcePrefix_error {src : Source} {pos : Nat} :
    sourcePrefix src = .error pos ↔ validateUtf8 src = some pos := by
  rw [← sourceStart_error]
  cases h : sourceStart src <;> simp [sourcePrefix, h]

theorem sourcePrefix_bounds {src : Source} {start stop : Nat}
    (h : sourcePrefix src = .ok (start, stop)) :
    sourceStart src = .ok start ∧ start ≤ stop ∧ stop ≤ src.length := by
  unfold sourcePrefix at h
  split at h
  · cases h
  next i hi =>
    cases h
    refine ⟨hi, ?_⟩
    by_cases hm : shebangEnd src start = start
    · rw [hm]
      exact ⟨Nat.le_refl _, sourceStart_bounds hi⟩
    · rw [shebangEnd_miss, not_not] at hm
      obtain ⟨h1, h2, ha⟩ := hm
      obtain ⟨lo, upper, _⟩ := shebangEnd_hit ⟨h1, h2⟩ ha
      exact ⟨by scalar_tac, upper⟩

end Spec.Rust

namespace seedbed_rust.shebang

open Spec.Rust

@[step]
theorem shebang_end_spec (src : Slice U8) (start : Usize) :
    shebang_end src start ⦃ r => r.val = shebangEnd (specSource src) start.val ⦄ := by
  unfold shebang_end shebangEnd
  step as ⟨pair, hp⟩
  unfold afterPair at hp
  split at hp
  next ho =>
    cases pair with
    | none => cases hp
    | some body =>
      have hb : body.val = start.val + 2 := Option.some.inj hp
      simp only [ho.1, ho.2, true_and, ← hb]
      step as ⟨atPos, ha⟩
      rw [← ha]
      step as ⟨bracket, he⟩
      cases bracket with
      | some _ => simp [(line.afterByte_some he).1]
      | none =>
        simp [line.afterByte_none he]
        step as ⟨result, hr⟩
        rw [lineEnd_plain] at hr
        cases result with
        | Err _ => cases hr
        | Ok stop =>
          have hs := Except.ok.inj hr
          rw [← hs]
          step as ⟨ending, hl⟩
          rw [← hl]
          cases ending <;> simp [specByteStep]
  next hn =>
    cases pair with
    | some _ => cases hp
    | none =>
      simp only [WP.spec_ok]
      exact (ite_eq_right (fun h => hn ⟨h.1, h.2.1⟩)).symm

def specPrefix : core.result.Result (Usize × Usize) Usize → Except Nat (Nat × Nat)
  | .Ok pair => .ok (pair.1.val, pair.2.val)
  | .Err i => .error i.val

@[step]
theorem source_prefix_spec (src : Slice U8) :
    source_prefix src ⦃ r => specPrefix r = sourcePrefix (specSource src) ⦄ := by
  unfold source_prefix sourcePrefix
  step as ⟨result, h⟩
  rw [← h]
  cases result with
  | Err _ => simp [input.specStart, specPrefix]
  | Ok start =>
    simp only [input.specStart]
    step as ⟨stop, hs⟩
    simp [specPrefix, hs]

end seedbed_rust.shebang
