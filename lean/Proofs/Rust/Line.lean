import Proofs.Rust.Source
import Spec.Rust.Line
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem normalizedByte_single {src : Source} {pos : Nat} {b : ByteStep}
    (h : normalizedByte src pos = some b) (hn : b.value ≠ 10) :
    b.next = pos + 1 := by
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
  split at he <;> cases he
  · exact False.elim (hn rfl)
  · rfl

theorem lineEnd_step (src : Source) (pos : Nat) (doc : Bool) :
    lineEnd src pos doc =
      match normalizedByte src pos with
      | none => .ok pos
      | some b =>
        if b.value = 10 then .ok pos
        else if doc ∧ b.value = 13 then .error pos
        else lineEnd src b.next doc := by
  unfold lineEnd
  rw [normalizedByte_stream]
  cases h : normalizedByte src pos with
  | none => simp
  | some b =>
    dsimp only
    by_cases hn : b.value = 10
    · simp [hn]
    rw [normalizedByte_single h hn]
    by_cases hc : b.value = 13 <;> cases doc <;>
      simp [hn, hc, Nat.add_assoc, Nat.add_comm 1]

inductive LineBoundary (src : Source) (doc : Bool) : Nat → Except Nat Nat → Prop
  | eof {pos} (h : normalizedByte src pos = none) : LineBoundary src doc pos (.ok pos)
  | lf {pos b} (h : normalizedByte src pos = some b) (hl : b.value = 10) :
      LineBoundary src doc pos (.ok pos)
  | cr {pos b} (h : normalizedByte src pos = some b) (hc : doc = true ∧ b.value = 13) :
      LineBoundary src doc pos (.error pos)
  | more {pos b result} (h : normalizedByte src pos = some b)
      (hl : b.value ≠ 10) (hc : ¬(doc = true ∧ b.value = 13))
      (rest : LineBoundary src doc b.next result) : LineBoundary src doc pos result

theorem lineEnd_boundary (src : Source) (pos : Nat) (doc : Bool) :
    LineBoundary src doc pos (lineEnd src pos doc) := by
  rw [lineEnd_step]
  cases h : normalizedByte src pos with
  | none => exact .eof h
  | some b =>
    dsimp only
    split
    next hl => exact .lf h hl
    next hl =>
      split
      next hc => exact .cr h hc
      next hc =>
        obtain ⟨_, _⟩ := normalizedByte_progress h
        exact .more h hl hc (lineEnd_boundary src b.next doc)
termination_by src.length - pos
decreasing_by scalar_tac

theorem lineEnd_iff {src : Source} {pos : Nat} {doc : Bool} {result : Except Nat Nat} :
    lineEnd src pos doc = result ↔ LineBoundary src doc pos result := by
  refine ⟨fun h => h ▸ lineEnd_boundary _ _ _, fun h => ?_⟩
  induction h with
  | eof he => rw [lineEnd_step, he]
  | lf h hl => rw [lineEnd_step, h]; simp [hl]
  | cr h hc => rw [lineEnd_step, h]; simp [hc.1, hc.2]
  | more h hl hc _ ih =>
    rw [lineEnd_step, h]
    dsimp only
    rw [ite_eq_right hl, ite_eq_right hc, ih]

theorem LineBoundary.bounds {src : Source} {pos : Nat} {doc : Bool} {result : Except Nat Nat}
    (h : LineBoundary src doc pos result) (hp : pos ≤ src.length) :
    match result with
    | .ok stop => pos ≤ stop ∧ stop ≤ src.length
    | .error i => doc = true ∧ pos ≤ i ∧ i < src.length := by
  induction h with
  | eof | lf => exact ⟨Nat.le_refl _, hp⟩
  | cr h hc =>
    obtain ⟨lo, hi⟩ := normalizedByte_progress h
    exact ⟨hc.1, Nat.le_refl _, Nat.lt_of_lt_of_le lo hi⟩
  | @more _ _ result h _ _ _ ih =>
    obtain ⟨lo, hi⟩ := normalizedByte_progress h
    specialize ih hi
    cases result <;> dsimp only at * <;> grind

theorem LineBoundary.terminator {src : Source} {pos : Nat} {doc : Bool} {result : Except Nat Nat}
    (h : LineBoundary src doc pos result) (hp : pos ≤ src.length) :
    match result with
    | .ok stop => stop = src.length ∨ ∃ next, normalizedByte src stop = some ⟨10, next⟩
    | .error i => normalizedByte src i = some ⟨13, i + 1⟩ := by
  induction h with
  | eof he => exact Or.inl (Nat.le_antisymm hp ((normalizedByte_none _ _).mp he))
  | lf h hl => exact Or.inr ⟨_, by rw [h, ← hl]⟩
  | cr h hc =>
    have hn := normalizedByte_single h (by rw [hc.2]; decide)
    dsimp only
    rw [h, ← hc.2, ← hn]
  | @more _ _ result h _ _ _ ih =>
    cases result <;> exact ih (normalizedByte_progress h).2

theorem lineComment_miss (src : Source) (pos : Nat) :
    lineComment src pos = .ok none ↔ ¬(src[pos]? = some 47 ∧ src[pos + 1]? = some 47) := by
  unfold lineComment
  split
  · dsimp only
    split <;> simp [*]
  · simp [*]

theorem lineComment_bounds (src : Source) (pos : Nat) :
    match lineComment src pos with
    | .ok none => True
    | .ok (some (_, stop)) => pos + 2 ≤ stop ∧ stop ≤ src.length
    | .error i => pos + 2 ≤ i ∧ i < src.length := by
  unfold lineComment
  by_cases h : src[pos]? = some 47 ∧ src[pos + 1]? = some 47
  · rw [ite_eq_left h]
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp h.2
    dsimp only
    cases he : lineEnd src (pos + 2) (lineStyle src (pos + 2) != .ordinary) with
    | error i => exact ((lineEnd_iff.mp he).bounds hl).2
    | ok stop => exact (lineEnd_iff.mp he).bounds hl
  · rw [ite_eq_right h]
    trivial

theorem bareCrAt_iff (src : Source) (pos : Nat) :
    bareCrAt src pos = true ↔ normalizedByte src pos = some ⟨13, pos + 1⟩ := by
  cases h : src[pos]? with
  | none => simp [bareCrAt, normalizedByte, h]
  | some x =>
    by_cases hc : x = 13 <;> by_cases hl : src[pos + 1]? = some 10 <;>
      simp [bareCrAt, normalizedByte, h, hc, hl]

theorem firstBareCr_none (src : Source) (pos stop : Nat) :
    firstBareCr src pos stop = none ↔
      ∀ i, pos ≤ i → i < stop → normalizedByte src i ≠ some ⟨13, i + 1⟩ := by
  simp only [firstBareCr, List.find?_eq_none, List.mem_range'_1, bareCrAt_iff]
  constructor
  · intro h i lo hi he
    have hb := (normalizedByte_progress he).2
    exact h i ⟨lo, by scalar_tac⟩ he
  · intro h i hi he
    exact h i hi.1 (by scalar_tac) he

theorem firstBareCr_some (src : Source) (pos stop i : Nat) :
    firstBareCr src pos stop = some i ↔
      pos ≤ i ∧ i < stop ∧ normalizedByte src i = some ⟨13, i + 1⟩ ∧
      ∀ j, pos ≤ j → j < i → normalizedByte src j ≠ some ⟨13, j + 1⟩ := by
  rw [firstBareCr, List.find?_eq_some_iff_getElem]
  simp only [List.getElem_range', Nat.one_mul, List.length_range', Bool.not_eq_true',
    bareCrAt_iff]
  constructor
  · rintro ⟨he, k, hk, rfl, h⟩
    refine ⟨by scalar_tac, by scalar_tac, he, ?_⟩
    intro j lo hi
    specialize h (j - pos) (by scalar_tac)
    rw [Nat.add_sub_of_le lo] at h
    intro hj
    rw [(bareCrAt_iff src j).mpr hj] at h
    cases h
  · rintro ⟨lo, hi, he, h⟩
    have hb := (normalizedByte_progress he).2
    refine ⟨he, i - pos, by scalar_tac, Nat.add_sub_of_le lo, ?_⟩
    intro j hj
    have hn := mt (bareCrAt_iff src (pos + j)).mp (h (pos + j) (by scalar_tac) (by scalar_tac))
    simpa using hn

theorem firstBareCr_step (src : Source) (pos stop : Nat) :
    firstBareCr src pos stop =
      if pos < stop ∧ pos < src.length then
        if src[pos]? = some 13 ∧ src[pos + 1]? ≠ some 10 then some pos
        else firstBareCr src (pos + 1) stop
      else none := by
  unfold firstBareCr
  split
  · rw [show min stop src.length - pos = min stop src.length - (pos + 1) + 1 by scalar_tac,
      List.range'_succ]
    split
    next h => exact List.find?_cons_of_pos (by simp [bareCrAt, h.1, h.2])
    next h => exact List.find?_cons_of_neg (by simpa [bareCrAt] using h)
  · rw [show min stop src.length - pos = 0 by scalar_tac]
    rfl

end Spec.Rust

namespace seedbed_rust.line

open Spec.Rust

theorem line_end_loop_spec (src : Slice U8) (pos : Usize) (doc : Bool) :
    line_end_loop pos src doc ⦃ r => input.specStart r = lineEnd (specSource src) pos.val doc ⦄ := by
  unfold line_end_loop
  step as ⟨entry, he⟩
  rw [lineEnd_step, ← he]
  cases entry with
  | none => simp [input.specStart]
  | some b =>
    have hr : normalizedByte (specSource src) pos.val = some (specByteStep b) := he.symm
    obtain ⟨lo, hi⟩ := normalizedByte_progress hr
    have eq : ∀ a c : U8, a = c ↔ a.val = c.val :=
      fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [Option.map_some, specByteStep]
    have ih := line_end_loop_spec src b.next doc
    cases doc <;> simp [eq]
    all_goals repeat' split
    all_goals first | exact ih | simp [input.specStart]
termination_by (specSource src).length - pos.val
decreasing_by
  simp only [specByteStep] at lo hi
  scalar_tac

@[step]
theorem line_end_spec (src : Slice U8) (pos : Usize) (doc : Bool) :
    line_end src pos doc ⦃ r => input.specStart r = lineEnd (specSource src) pos.val doc ⦄ :=
  line_end_loop_spec src pos doc

@[step]
theorem after_byte_spec (src : Slice U8) (pos : Usize) (byte : U8) :
    after_byte src pos byte ⦃ r =>
      r.map (·.val) = afterByte (specSource src) pos.val byte.val ⦄ := by
  unfold after_byte afterByte specSource
  dsimp only
  split
  · step as ⟨b, hb⟩
    rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
    have eq : b = byte ↔ b.val = byte.val :=
      ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [Option.map_some, Option.some.injEq, ← hb, eq]
    split
    · step as ⟨next, hn⟩
      simp [hn]
    · simp
  · rw [List.getElem?_eq_none (by simp; scalar_tac)]
    simp

theorem afterByte_none {src : Source} {pos byte : Nat}
    (h : (none : Option Nat) = afterByte src pos byte) : src[pos]? ≠ some byte := by
  simpa [afterByte] using h

theorem afterByte_some {src : Source} {pos byte next : Nat}
    (h : some next = afterByte src pos byte) : src[pos]? = some byte ∧ next = pos + 1 := by
  unfold afterByte at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · cases h

def specStyle : CommentStyle → Spec.Rust.CommentStyle
  | .Ordinary => .ordinary
  | .Inner => .inner
  | .Outer => .outer

@[step]
theorem line_style_spec (src : Slice U8) (body : Usize) :
    line_style src body ⦃ r => specStyle r = lineStyle (specSource src) body.val ⦄ := by
  unfold line_style lineStyle
  step as ⟨bang, hb⟩
  cases bang with
  | some next => simp [specStyle, (afterByte_some hb).1]
  | none =>
    simp [afterByte_none hb]
    step as ⟨slash, hs⟩
    cases slash with
    | none => simp [specStyle, afterByte_none hs]
    | some next =>
      obtain ⟨he, hn⟩ := afterByte_some hs
      simp only [he, true_and, ← hn]
      step as ⟨last, hl⟩
      cases last with
      | none => simp [specStyle, afterByte_none hl]
      | some _ => simp [specStyle, (afterByte_some hl).1]

def specComment : core.result.Result (Option (CommentStyle × Usize)) Usize →
    Except Nat (Option (Spec.Rust.CommentStyle × Nat))
  | .Ok item => .ok (item.map fun p => (specStyle p.1, p.2.val))
  | .Err i => .error i.val

@[step]
theorem line_comment_spec (src : Slice U8) (pos : Usize) :
    line_comment src pos ⦃ r => specComment r = lineComment (specSource src) pos.val ⦄ := by
  unfold line_comment lineComment
  step as ⟨first, hf⟩
  cases first with
  | none => simp [specComment, afterByte_none hf]
  | some next =>
    obtain ⟨h1, hn⟩ := afterByte_some hf
    simp only [h1, true_and, ← hn]
    step as ⟨second, hs⟩
    cases second with
    | none => simp [specComment, afterByte_none hs]
    | some body =>
      obtain ⟨h2, hb⟩ := afterByte_some hs
      have h : body.val = pos.val + 2 := by scalar_tac
      simp only [h2, ↓reduceIte, ← h]
      step as ⟨style, he⟩
      rw [← he]
      cases style <;> simp [specStyle] <;> step as ⟨res, hr⟩ <;>
        erw [← hr] <;> cases res <;> simp [input.specStart, specComment, specStyle]

theorem first_bare_cr_loop_spec (src : Slice U8) (pos stop : Usize) :
    first_bare_cr_loop src pos stop ⦃ r =>
      r.map (·.val) = firstBareCr (specSource src) pos.val stop.val ⦄ := by
  unfold first_bare_cr_loop
  rw [firstBareCr_step]
  have hl : (specSource src).length = src.length := by simp [specSource]
  dsimp only
  split
  · split
    · rw [ite_eq_left (show pos.val < stop.val ∧ pos.val < (specSource src).length
          by constructor <;> scalar_tac)]
      step as ⟨entry, he⟩
      cases entry with
      | none =>
        simp only [afterByte_none he, false_and, ↓reduceIte]
        step as ⟨next, hn⟩
        rw [← hn]
        exact first_bare_cr_loop_spec src next stop
      | some next =>
        obtain ⟨hc, hn⟩ := afterByte_some he
        simp only [hc, true_and, ← hn]
        step as ⟨lf, hf⟩
        cases lf with
        | none => simp [afterByte_none hf]
        | some last =>
          rw [(afterByte_some hf).1]
          simp [hn]
          step as ⟨i, hi⟩
          rw [← hi]
          exact first_bare_cr_loop_spec src i stop
    · rw [ite_eq_right (by scalar_tac)]
      simp
  · rw [ite_eq_right (by scalar_tac)]
    simp
termination_by stop.val - pos.val
decreasing_by all_goals scalar_tac

@[step]
theorem first_bare_cr_spec (src : Slice U8) (pos stop : Usize) :
    first_bare_cr src pos stop ⦃ r =>
      r.map (·.val) = firstBareCr (specSource src) pos.val stop.val ⦄ :=
  first_bare_cr_loop_spec src pos stop

end seedbed_rust.line
