import Proofs.Rust.Line
import Spec.Rust.Block
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem afterPair_progress {src : Source} {pos a b next : Nat}
    (h : afterPair src pos a b = some next) :
    next = pos + 2 ∧ next ≤ src.length := by
  unfold afterPair at h
  split at h
  next hp =>
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hp.2
    cases h
    exact ⟨rfl, hl⟩
  · cases h

theorem blockWidth_bounds (src : Source) (depth width : Nat)
    (h : blockWidth src depth = some width) :
    2 * (depth + 1) ≤ width ∧ width ≤ src.length := by
  match src with
  | [] | [_] => simp [blockWidth] at h
  | x :: y :: rest =>
    rw [blockWidth] at h
    simp only [List.length_cons]
    split at h
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := blockWidth_bounds rest (depth + 1) n hn
      constructor <;> scalar_tac
    split at h
    · split at h
      · cases h
        constructor <;> scalar_tac
      · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := blockWidth_bounds rest (depth - 1) n hn
        constructor <;> scalar_tac
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := blockWidth_bounds (y :: rest) depth n hn
      simp only [List.length_cons] at ih
      constructor <;> scalar_tac

theorem blockEnd_bounds {src : Source} {pos depth stop : Nat}
    (h : blockEnd src pos depth = some stop) :
    pos + 2 * (depth + 1) ≤ stop ∧ stop ≤ src.length := by
  obtain ⟨width, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  have hb := blockWidth_bounds _ _ _ hw
  rw [List.length_drop] at hb
  constructor <;> scalar_tac

theorem blockEnd_step (src : Source) (pos depth : Nat) (hp : pos < src.length) :
    blockEnd src pos depth =
      match afterPair src pos 47 42 with
      | some next => blockEnd src next (depth + 1)
      | none =>
        match afterPair src pos 42 47 with
        | some next => if depth = 0 then some next else blockEnd src next (depth - 1)
        | none => blockEnd src (pos + 1) depth := by
  unfold blockEnd afterPair
  rw [List.drop_eq_getElem_cons hp, List.getElem?_eq_getElem hp]
  by_cases hn : pos + 1 < src.length
  · rw [List.drop_eq_getElem_cons hn, List.getElem?_eq_getElem hn, blockWidth]
    simp only [Option.some.injEq]
    split
    · simp [Option.map_map, Function.comp_def, Nat.add_assoc]
    · split
      · split <;> simp [*, Option.map_map, Function.comp_def, Nat.add_assoc]
      · simp [Option.map_map, Function.comp_def, Nat.add_assoc]
  · have he := Nat.le_of_not_gt hn
    simp [List.getElem?_eq_none he, List.drop_eq_nil_of_le he, blockWidth]

theorem outer_no_immediate_child {src : Source} {body : Nat}
    (h : blockStyle src body = .outer) : afterPair src (body + 1) 47 42 = none := by
  unfold blockStyle at h
  split at h
  · cases h
  split at h
  next ho => simp [afterPair, ho.2.2]
  · cases h

theorem blockComment_miss (src : Source) (pos : Nat) :
    blockComment src pos = .ok none ↔ afterPair src pos 47 42 = none := by
  unfold blockComment
  repeat' split
  all_goals simp [*]
  all_goals split <;> simp

theorem blockComment_bounds (src : Source) (pos : Nat) :
    match blockComment src pos with
    | .ok none => True
    | .ok (some (_, stop)) => pos + 4 ≤ stop ∧ stop ≤ src.length
    | .error (.unterminated _ start) => start = pos ∧ pos + 2 ≤ src.length
    | .error (.bareCr i) => pos + 2 ≤ i ∧ i < src.length := by
  unfold blockComment
  cases ho : afterPair src pos 47 42 with
  | none => trivial
  | some body =>
    obtain ⟨rfl, hl⟩ := afterPair_progress ho
    dsimp only
    cases he : blockEnd src (pos + 2) 0 with
    | none => exact ⟨rfl, hl⟩
    | some stop =>
      have hb := blockEnd_bounds he
      cases blockStyle src (pos + 2)
      · exact hb
      all_goals
        dsimp only
        cases hc : firstBareCr src (pos + 2) stop with
        | none => exact hb
        | some i =>
          obtain ⟨lo, hi, _⟩ := (firstBareCr_some _ _ _ _).mp hc
          exact ⟨lo, Nat.lt_of_lt_of_le hi hb.2⟩

end Spec.Rust

namespace seedbed_rust.block

open Spec.Rust

@[step]
theorem after_pair_spec (src : Slice U8) (pos : Usize) (a b : U8) :
    after_pair src pos a b ⦃ r =>
      r.map (·.val) = afterPair (specSource src) pos.val a.val b.val ⦄ := by
  unfold after_pair afterPair
  step as ⟨entry, he⟩
  cases entry with
  | none => simp [line.afterByte_none he]
  | some next =>
    obtain ⟨ha, hn⟩ := line.afterByte_some he
    step as ⟨result, hr⟩
    rw [hr]
    simp [afterByte, ha, hn]

theorem block_end_loop_spec (src : Slice U8) (pos depth : Usize)
    (hd : 2 * depth.val ≤ pos.val) :
    block_end_loop src pos depth ⦃ r =>
      r.map (·.val) = blockEnd (specSource src) pos.val depth.val ⦄ := by
  unfold block_end_loop
  have hlen : (specSource src).length = src.length := by simp [specSource]
  dsimp only
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    rw [blockEnd_step _ _ _ hp]
    step as ⟨opening, ho⟩
    rw [← ho]
    cases opening with
    | some next =>
      obtain ⟨he, hl⟩ := afterPair_progress ho.symm
      step as ⟨up, hu⟩
      simp only [Option.map_some, ← hu]
      exact block_end_loop_spec src next up (by scalar_tac)
    | none =>
      simp only [Option.map_none]
      step as ⟨closing, hc⟩
      rw [← hc]
      cases closing with
      | none =>
        step as ⟨next, hn⟩
        simp only [Option.map_none, ← hn]
        exact block_end_loop_spec src next depth (by scalar_tac)
      | some next =>
        obtain ⟨he, hl⟩ := afterPair_progress hc.symm
        simp only [Option.map_some]
        split
        · simp [*]
        · rw [ite_eq_right (show depth.val ≠ 0 by scalar_tac)]
          step as ⟨down, h⟩
          rw [← h]
          exact block_end_loop_spec src next down (by scalar_tac)
  · have he : (specSource src).length ≤ pos.val := by scalar_tac
    simp [blockEnd, List.drop_eq_nil_of_le he, blockWidth]
termination_by src.length - pos.val
decreasing_by all_goals scalar_tac

@[step]
theorem block_end_spec (src : Slice U8) (pos : Usize) :
    block_end src pos ⦃ r => r.map (·.val) = blockEnd (specSource src) pos.val 0 ⦄ :=
  block_end_loop_spec src pos 0#usize (Nat.zero_le _)

@[step]
theorem block_style_spec (src : Slice U8) (body : Usize) :
    block_style src body ⦃ r => line.specStyle r = blockStyle (specSource src) body.val ⦄ := by
  unfold block_style blockStyle
  step as ⟨bang, hb⟩
  cases bang with
  | some _ => simp [line.specStyle, (line.afterByte_some hb).1]
  | none =>
    simp [line.afterByte_none hb]
    step as ⟨star, hs⟩
    cases star with
    | none => simp [line.specStyle, line.afterByte_none hs]
    | some next =>
      obtain ⟨he, hn⟩ := line.afterByte_some hs
      simp only [he, true_and, ← hn]
      step as ⟨second, hr⟩
      cases second with
      | some _ => simp [line.specStyle, (line.afterByte_some hr).1]
      | none =>
        simp [line.afterByte_none hr]
        step as ⟨slash, hl⟩
        cases slash with
        | none => simp [line.specStyle, line.afterByte_none hl]
        | some _ => simp [line.specStyle, (line.afterByte_some hl).1]

def specBlock : core.result.Result (Option (line.CommentStyle × Usize)) BlockError →
    Except Spec.Rust.BlockError (Option (Spec.Rust.CommentStyle × Nat))
  | .Ok item => .ok (item.map fun p => (line.specStyle p.1, p.2.val))
  | .Err (.Unterminated style start) => .error (.unterminated (line.specStyle style) start.val)
  | .Err (.BareCr pos) => .error (.bareCr pos.val)

@[step]
theorem block_comment_spec (src : Slice U8) (pos : Usize) :
    block_comment src pos ⦃ r => specBlock r = blockComment (specSource src) pos.val ⦄ := by
  unfold block_comment blockComment
  step as ⟨opening, ho⟩
  rw [← ho]
  cases opening with
  | none => simp [specBlock]
  | some body =>
    simp only [Option.map_some]
    step as ⟨style, hs⟩
    step as ⟨closing, hc⟩
    rw [← hc, ← hs]
    cases closing with
    | none => simp [specBlock]
    | some stop =>
      cases style <;> simp [line.specStyle, specBlock]
      all_goals
        step as ⟨cr, he⟩
        rw [← he]
        cases cr <;> simp

end seedbed_rust.block
