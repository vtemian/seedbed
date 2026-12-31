import Proofs.Rust.Token
import Spec.Rust.Cursor
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem nextSignificant_bounds (ts : List Token) (pos : Nat) :
    pos ≤ nextSignificant ts pos ∧
      (pos ≤ ts.length → nextSignificant ts pos ≤ ts.length) := by
  have h := List.findIdx_le_length (xs := ts.drop pos) (p := significant ∘ Token.kind)
  rw [List.length_drop] at h
  unfold nextSignificant
  constructor <;> scalar_tac

theorem nextSignificant_step (ts : List Token) (pos : Nat) :
    nextSignificant ts pos =
      match ts[pos]?.map Token.kind with
      | none => pos
      | some k => if significant k then pos else nextSignificant ts (pos + 1) := by
  unfold nextSignificant
  by_cases hp : pos < ts.length
  · rw [List.getElem?_eq_getElem hp, List.drop_eq_getElem_cons hp, List.findIdx_cons]
    simp only [Function.comp_apply, Option.map_some]
    split <;> simp [Nat.add_assoc, Nat.add_comm 1]
  · have he := Nat.le_of_not_gt hp
    simp [List.getElem?_eq_none he, List.drop_eq_nil_of_le he]

private theorem filter_first (p : Token → Bool) (ts : List Token) :
    ts.filter p =
      match ts[ts.findIdx p]? with
      | none => []
      | some t => t :: (ts.drop (ts.findIdx p + 1)).filter p := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons, List.findIdx_cons]
    split
    · rfl
    · exact ih

theorem visibleSuffix_next (ts : List Token) (pos : Nat) :
    visibleSuffix ts pos =
      match ts[nextSignificant ts pos]? with
      | none => []
      | some t => t :: visibleSuffix ts (nextSignificant ts pos + 1) := by
  unfold visibleSuffix nextSignificant
  rw [filter_first, List.getElem?_drop]
  simp only [List.drop_drop, Nat.add_assoc]

theorem expandTokens_kinds (start : Nat) (entries : List (TokenKind × Nat)) :
    (expandTokens start entries).map Token.kind = entries.map Prod.fst := by
  induction entries generalizing start with
  | nil => rfl
  | cons x xs ih => simp [expandTokens, ih]

end Spec.Rust

namespace seedbed_rust.cursor

open Spec.Rust

def specTokens (ts : Slice token.Token) : List Token :=
  expandTokens 0 (ts.val.map token.specEntry)

theorem specTokens_kind (ts : Slice token.Token) (pos : Nat) :
    (specTokens ts)[pos]?.map Token.kind = ts.val[pos]?.map (fun t => token.specKind t.kind) := by
  rw [← List.getElem?_map, specTokens, expandTokens_kinds, List.map_map, List.getElem?_map]
  rfl

@[step]
theorem significant_spec (kind : token.TokenKind) :
    significant kind ⦃ r => r = Spec.Rust.significant (token.specKind kind) ⦄ := by
  cases kind <;> simp [significant, token.specKind, Spec.Rust.significant]
  all_goals rename_i style; cases style <;> simp [line.specStyle]

theorem next_significant_loop_spec (ts : Slice token.Token) (pos : Usize) :
    next_significant_loop ts pos ⦃ r => r.val = nextSignificant (specTokens ts) pos.val ⦄ := by
  unfold next_significant_loop
  rw [nextSignificant_step, specTokens_kind]
  dsimp only
  split
  · step as ⟨t, ht⟩
    step as ⟨visible, hv⟩
    rw [List.getElem?_eq_getElem (by scalar_tac)]
    simp only [Option.map_some, ← ht, ← hv]
    cases visible
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨next, hn⟩
      rw [← hn]
      exact next_significant_loop_spec ts next
    · simp
  · rw [List.getElem?_eq_none (by scalar_tac)]
    simp
termination_by ts.length - pos.val
decreasing_by scalar_tac

@[step]
theorem next_significant_spec (ts : Slice token.Token) (pos : Usize) :
    next_significant ts pos ⦃ r => r.val = nextSignificant (specTokens ts) pos.val ⦄ :=
  next_significant_loop_spec ts pos

end seedbed_rust.cursor
