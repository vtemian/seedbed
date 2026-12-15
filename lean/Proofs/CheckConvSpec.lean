import Proofs.CheckBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def follows (src : List Nat) (stop : Nat) (y : Spec.Tok) : Bool :=
  y.kind == .Name && y.start == stop && Spec.Check.conversionNameOk src y

def convStep (src : List Nat) (st : Option Nat) (y : Spec.Tok) : Option (Option Nat) :=
  match st with
  | some s => if follows src s y then some none else none
  | none => if y.kind == .Exclamation then some (some y.stop) else some none

def convBad (src : List Nat) (st : Option Nat) : List Spec.Tok → Bool
  | [] => st.isSome
  | y :: r =>
    match convStep src st y with
    | none => true
    | some st' => convBad src st' r

theorem conv_nil (src : List Nat) : ¬ Spec.conversion src [] := by
  simp [Spec.conversion]

theorem conv_cons (src : List Nat) (x : Spec.Tok) (r : List Spec.Tok) :
    Spec.conversion src (x :: r) ↔
      Spec.Check.conversionAt src (x :: r) 0 = true ∨ Spec.conversion src r := by
  unfold Spec.conversion
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact Or.inl h
    | succ i =>
      right
      refine ⟨i, by simp at hi; scalar_tac, ?_⟩
      simpa [Spec.Check.conversionAt] using h
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨0, by simp, h⟩
    · exact ⟨i + 1, by simp; scalar_tac, by simpa [Spec.Check.conversionAt] using h⟩

theorem at0_single (src : List Nat) (x : Spec.Tok) :
    Spec.Check.conversionAt src [x] 0 = (x.kind == .Exclamation) := by
  simp [Spec.Check.conversionAt]

theorem at0_pair (src : List Nat) (x y : Spec.Tok) (r : List Spec.Tok) :
    Spec.Check.conversionAt src (x :: y :: r) 0 =
      (x.kind == .Exclamation && !follows src x.stop y) := by
  simp [Spec.Check.conversionAt, follows]

theorem conv_main (src : List Nat) (L : List Spec.Tok) :
    (convBad src none L = true ↔ Spec.conversion src L) ∧
    ∀ stop, (match L with
      | [] => True
      | y :: r => convBad src (some stop) (y :: r) = true ↔
          (follows src stop y = false ∨ Spec.conversion src r)) := by
  induction L with
  | nil => exact ⟨by simp [convBad, conv_nil], fun _ => trivial⟩
  | cons x r ih =>
    obtain ⟨hA, hB⟩ := ih
    constructor
    · rw [conv_cons]
      by_cases hx : x.kind = .Exclamation
      · have e : convBad src none (x :: r) = convBad src (some x.stop) r := by
          simp [convBad, convStep, hx]
        rw [e]
        cases r with
        | nil =>
          simp [convBad, at0_single, hx, conv_nil]
        | cons y r' =>
          have hb := hB x.stop
          simp only at hb
          rw [hb, at0_pair]
          by_cases hf : follows src x.stop y = true
          · have hy : y.kind = .Name := by simp [follows] at hf; exact hf.1
            have hc : Spec.conversion src (y :: r') ↔ Spec.conversion src r' := by
              rw [conv_cons]
              have : Spec.Check.conversionAt src (y :: r') 0 = false := by
                cases r' with
                | nil => simp [at0_single, hy]
                | cons z r'' => simp [at0_pair, hy]
              simp [this]
            simp [hf, hx, hc]
          · have hf' : follows src x.stop y = false := by simpa using hf
            simp [hf', hx]
      · have e : convBad src none (x :: r) = convBad src none r := by
          simp [convBad, convStep, hx]
        rw [e, hA]
        have : Spec.Check.conversionAt src (x :: r) 0 = false := by
          cases r with
          | nil => simp [at0_single, hx]
          | cons y r' => simp [at0_pair, hx]
        simp [this]
    · intro stop
      have e : convBad src (some stop) (x :: r) =
          (!follows src stop x || convBad src none r) := by
        by_cases hf : follows src stop x = true <;> simp [convBad, convStep, hf]
      dsimp only
      rw [e, Bool.or_eq_true, hA]
      simp

end seedbed_python.checkpass
