import Proofs.TypeScript.Lexical.Punctuator
import Proofs.TypeScript.Lexical.PunctuatorSplit
import Spec.TypeScript.Lexical.PunctuatorSpans
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.punctuator

open Spec.TypeScript

@[step]
theorem contextual_after_spec (src : Slice U8) (first : source.ByteStep) (goal : token.Goal)
    (mode : token.Mode) :
    contextual_after src first goal mode ⦃ r => r.map specLexeme =
      (punctuatorAfter (specSource src) (specByteStep first) (specMode mode)).map
        (contextualHit first.next.val (specGoal goal)) ⦄ := by
  unfold contextual_after punctuatorAfter
  step as ⟨entries, he⟩
  step as ⟨hit, hh⟩
  simp only [specByteStep, ← he, ← hh]
  cases hit with
  | none => simp
  | some pair =>
    obtain ⟨k, q⟩ := pair
    step as ⟨short, hs⟩
    cases short <;> simp [specLexeme, contextualHit, ← hs]

@[step]
theorem scan_contextual_punctuator_spec (src : Slice U8) (pos : Usize) (goal : token.Goal)
    (mode : token.Mode) :
    scan_contextual_punctuator src pos goal mode ⦃ r => r.map specLexeme =
      contextualPunctuator (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  unfold scan_contextual_punctuator contextualPunctuator Spec.TypeScript.punctuator
  step as ⟨first, hr⟩
  rw [← hr]
  cases first with
  | none => simp
  | some f =>
    have hn : f.next.val = pos.val + 1 := by
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hr.symm
      exact (congrArg ByteStep.next he).symm
    simpa [hn] using contextual_after_spec src f goal mode

@[step]
theorem scan_type_open_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    scan_type_open src pos mode ⦃ r => r.map (·.val) =
      typeOpen (specSource src) pos.val (specMode mode) ⦄ := by
  unfold scan_type_open typeOpen
  step as ⟨hit, hh⟩
  rw [specGoal] at hh
  rw [← hh]
  cases hit with
  | none => simp
  | some pair =>
    obtain ⟨k, q⟩ := pair
    simp [parser.kind_eq, specLexeme, show specTokenKind .Less = .less from rfl]
    split <;> simp_all

@[step]
theorem scan_type_close_spec (src : Slice U8) (pos : Usize) :
    scan_type_close src pos ⦃ r => r.map (·.val) = typeClose (specSource src) pos.val ⦄ := by
  unfold scan_type_close typeClose
  step as ⟨hit, hh⟩
  rw [specGoal, specMode] at hh
  rw [← hh]
  cases hit with
  | none => simp
  | some pair =>
    obtain ⟨k, q⟩ := pair
    simp [parser.kind_eq, specLexeme, show specTokenKind .Greater = .greater from rfl]
    split <;> simp_all

@[step]
theorem scan_type_prefix_spec (src : Slice U8) (pos : Usize) :
    scan_type_prefix src pos ⦃ r => r.map specLexeme = typePrefix (specSource src) pos.val ⦄ := by
  unfold scan_type_prefix typePrefix
  step as ⟨hit, hh⟩
  rw [specGoal, specMode] at hh
  rw [← hh]
  cases hit with
  | none => simp
  | some pair =>
    obtain ⟨k, q⟩ := pair
    simp [parser.kind_eq, specLexeme, Option.filter,
      show specTokenKind .Star = .star from rfl,
      show specTokenKind .Question = .question from rfl]
    split_ifs <;> simp_all [specLexeme]

def PreservesSuffix (src : Source) (pos : Nat) (mode : Mode) :
    Option PunctuatorHit → Option PunctuatorHit → Prop
  | none, none => ∀ kind stop, ¬ SpellsPunctuator src pos mode kind stop
  | some (full, finish), some (kind, stop) =>
    (∀ k q, SpellsPunctuator src pos mode k q → q ≤ finish) ∧
    ∃ consumed rest, (full, consumed ++ rest) ∈ ordinaryPunctuators ∧
      (kind, consumed) ∈ ordinaryPunctuators ∧ src.drop pos = consumed ++ src.drop stop ∧
      src.drop stop = rest ++ src.drop finish
  | _, _ => False

theorem punctuator_suffix (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan_punctuator src pos mode ⦃ whole =>
      scan_contextual_punctuator src pos goal mode ⦃ hit =>
        PreservesSuffix (specSource src) pos.val (specMode mode)
          (whole.map specLexeme) (hit.map specLexeme) ⦄ ⦄ := by
  apply WP.spec_mono (scan_punctuator_spec src pos mode)
  intro whole hw
  apply WP.spec_mono (scan_contextual_punctuator_spec src pos goal mode)
  intro hit hh
  rw [hw, hh]
  cases he : contextualPunctuator (specSource src) pos.val (specGoal goal) (specMode mode) with
  | none =>
    have hn := (contextualPunctuator_none _ _ _ _).mp he
    rw [(punctuator_none_iff _ _ _).mpr hn]
    exact hn
  | some pair =>
    obtain ⟨k, q⟩ := pair
    obtain ⟨_, full, finish, consumed, rest, hp, hs⟩ := contextualPunctuator_suffix he
    rw [hp]
    exact ⟨fun _ _ => punctuator_longest hp, consumed, rest, hs⟩

end seedbed_typescript.scanner.punctuator
