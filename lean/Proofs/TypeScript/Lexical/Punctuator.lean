import Proofs.TypeScript.Lexical.PunctuatorGuard
import Proofs.TypeScript.Lexical.PunctuatorTable
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.punctuator

open Spec.TypeScript

private theorem match_cons (src : Source) (pos b : Nat) (bs : List Nat) :
    matchBytes src pos (b :: bs) =
      (matchBytes src pos [b]).bind fun next => matchBytes src next bs :=
  run.matchBytes_append src pos [b] bs

@[step]
theorem match_tail_spec (src : Slice U8) (next : Usize) (e : Entry) :
    match_tail src next e ⦃ r => r.map (·.val) =
      matchBytes (specSource src) next.val (specEntry e).2 ⦄ := by
  obtain ⟨k, a, b, c⟩ := e
  by_cases ha : a = 0#u8
  · simp [ha, match_tail, specEntry, tailBytes, matchBytes]
  simp [ha, match_tail, specEntry, tailBytes]
  step as ⟨x, hx⟩
  rw [match_cons, ← hx]
  cases x with
  | none => simp
  | some i =>
    simp only [Option.map_some, Option.bind_some]
    by_cases hb : b = 0#u8
    · simp [hb, matchBytes]
    simp only [hb, ↓reduceIte]
    step as ⟨y, hy⟩
    rw [match_cons, ← hy]
    cases y with
    | none => simp
    | some j =>
      simp only [Option.map_some, Option.bind_some]
      by_cases hc : c = 0#u8
      · simp [hc, matchBytes]
      simpa only [hc, ↓reduceIte] using match_byte_spec src j c

@[step]
theorem candidate_spec (src : Slice U8) (next : Usize) (mode : token.Mode) (e : Entry) :
    candidate src next mode e ⦃ r => r.map specLexeme =
      punctuatorTail (specSource src) next.val (specMode mode) (specEntry e) ⦄ := by
  obtain ⟨k, a, b, c⟩ := e
  unfold candidate punctuatorTail
  step as ⟨stop, hs⟩
  rw [← hs]
  cases stop with
  | none => simp
  | some q =>
    step as ⟨valid, hv⟩
    cases valid <;> simp [specLexeme, specEntry, ← hv]

private theorem select_loop_spec (src : Slice U8) (next : Usize) (mode : token.Mode)
    (entries : Slice Entry) (i : Usize) :
    select_loop src next mode entries i ⦃ r => r.map specLexeme =
      ((entries.val.drop i.val).map specEntry).findSome?
        (punctuatorTail (specSource src) next.val (specMode mode)) ⦄ := by
  unfold select_loop
  dsimp only
  split
  · have hi : i.val < entries.val.length := by scalar_tac
    step as ⟨e, he⟩
    step as ⟨hit, hh⟩
    rw [List.drop_eq_getElem_cons hi, ← he, List.map_cons, List.findSome?_cons, ← hh]
    cases hit with
    | some hit => simp only [WP.spec_ok, Option.map_some]
    | none =>
      step as ⟨j, hj⟩
      rw [← hj]
      exact select_loop_spec src next mode entries j
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by entries.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem select_spec (src : Slice U8) (next : Usize) (mode : token.Mode) (entries : Slice Entry) :
    select src next mode entries ⦃ r => r.map specLexeme =
      (entries.val.map specEntry).findSome?
        (punctuatorTail (specSource src) next.val (specMode mode)) ⦄ := by
  simpa [select] using select_loop_spec src next mode entries 0#usize

@[step]
theorem scan_punctuator_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    scan_punctuator src pos mode ⦃ r => r.map specLexeme =
      Spec.TypeScript.punctuator (specSource src) pos.val (specMode mode) ⦄ := by
  unfold scan_punctuator Spec.TypeScript.punctuator
  step as ⟨first, hr⟩
  rw [← hr]
  cases first with
  | none => simp
  | some f =>
    step as ⟨entries, he⟩
    simpa [he, punctuatorAfter, specByteStep] using select_spec src f.next mode entries

@[step]
theorem scan_optional_chain_punctuator_spec (src : Slice U8) (pos : Usize) :
    scan_optional_chain_punctuator src pos ⦃ r => r.map (·.val) =
      optionalChainPunctuator (specSource src) pos.val ⦄ := by
  unfold scan_optional_chain_punctuator optionalChainPunctuator
  step as ⟨hit, hh⟩
  rw [specMode] at hh
  rw [← hh]
  cases hit with
  | none => simp
  | some pair =>
    obtain ⟨k, q⟩ := pair
    simp [parser.kind_eq, specLexeme, show specTokenKind .QuestionDot = .questionDot from rfl]
    split <;> simp_all

@[step]
theorem scan_division_punctuator_spec (src : Slice U8) (pos : Usize) :
    scan_division_punctuator src pos ⦃ r => r.map specLexeme =
      divisionPunctuator (specSource src) pos.val ⦄ := by
  unfold scan_division_punctuator divisionPunctuator
  step as ⟨hit, hh⟩
  rw [specMode] at hh
  rw [← hh]
  cases hit with
  | none => simp
  | some pair =>
    obtain ⟨k, q⟩ := pair
    simp [parser.kind_eq, specLexeme, Option.filter,
      show specTokenKind .Slash = .slash from rfl,
      show specTokenKind .SlashAssign = .slashAssign from rfl]
    split_ifs <;> simp_all [specLexeme]

end seedbed_typescript.scanner.punctuator
