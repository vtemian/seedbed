import Proofs.TypeScript.Lexical.StringLiteral
import Spec.TypeScript.Full.ClassConstructorRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.constructor_word

open Spec.TypeScript scanner.string

private def remaining : Prefix → List Nat
  | .Start => [99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114]
  | .C => [111, 110, 115, 116, 114, 117, 99, 116, 111, 114]
  | .Co => [110, 115, 116, 114, 117, 99, 116, 111, 114]
  | .Con => [115, 116, 114, 117, 99, 116, 111, 114]
  | .Cons => [116, 114, 117, 99, 116, 111, 114]
  | .Const => [114, 117, 99, 116, 111, 114]
  | .Constr => [117, 99, 116, 111, 114]
  | .Constru => [99, 116, 111, 114]
  | .Construc => [116, 111, 114]
  | .Construct => [111, 114]
  | .Constructo => [114]
  | .Complete => []

private def fits (xs : List Nat) : Option Prefix → Bool
  | none => false
  | some p => xs == remaining p

private theorem advance_spec (p : Prefix) (u : U32) (rest : List Nat) :
    advance p u ⦃ next => fits rest next = (u.val :: rest == remaining p) ⦄ := by
  cases p <;> simp [advance, WP.spec_ok, UScalar.eq_equiv, remaining, fits] <;>
    split <;> simp_all

private theorem consume_spec (p : Prefix) (units : Utf16Units) (rest : List Nat) :
    consume p units ⦃ next => fits rest next = (specUnits units ++ rest == remaining p) ⦄ := by
  cases units with
  | Empty => rw [consume, WP.spec_ok]; rfl
  | Single u => exact advance_spec p u rest
  | Pair u v =>
    rw [consume]
    apply WP.spec_bind (advance_spec p u (v.val :: rest))
    intro next eq
    cases next with
    | none => rw [WP.spec_ok]; exact eq
    | some q =>
      apply WP.spec_mono (advance_spec q v rest)
      intro out answer
      exact answer.trans eq

private theorem matches_loop_spec {src : Slice U8} {q : scanner.string.StringQuote}
    {start stop : Usize} {xs : List Nat} (h : Replays src q stop start xs) (p : Prefix) :
    matches_word_loop src q start stop p ⦃ b => b = (xs == remaining p) ⦄ := by
  induction h generalizing p with
  | done =>
    rw [matches_word_loop.eq_def]
    split
    · scalar_tac
    cases p <;> rw [WP.spec_ok] <;> rfl
  | @more pos unit rest read lo hi tail ih =>
    rw [matches_word_loop.eq_def]
    split
    · rw [read, Std.bind_ok]
      apply WP.spec_bind (consume_spec p unit.units rest)
      intro next eq
      cases next with
      | none => rw [WP.spec_ok]; exact eq
      | some r =>
        apply WP.spec_mono (ih r)
        intro b same
        exact same.trans eq
    · scalar_tac

theorem decoded_spec (src : Slice U8) (start : Usize) :
    decoded src start ⦃ r => r = Full.quotedName (specSource src) start.val ⦄ := by
  rw [decoded, Full.quotedName]
  apply WP.spec_bind (scan_string_literal_spec src start)
  intro r post
  obtain ⟨eq, replay⟩ := post
  cases hs : stringLiteral (specSource src) start.val with
  | error =>
    rw [hs] at eq
    cases r <;> first | contradiction | erw [WP.spec_ok]
  | ok x =>
    rw [hs] at eq
    cases x with
    | none =>
      rcases r with (_ | ⟨actual⟩) | err
      · erw [WP.spec_ok]
      · cases Except.ok.inj eq
      · contradiction
    | some literal =>
      cases r with
      | Err => contradiction
      | Ok x =>
        cases x with
        | none => cases Except.ok.inj eq
        | some actual =>
          obtain ⟨_, first, last, hf, hl, hr⟩ := replay actual literal rfl hs
          have max := first.hmax
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          have left : a = first := UScalar.eq_of_val_eq (by scalar_tac)
          have right : b = last := UScalar.eq_of_val_eq (by scalar_tac)
          rw [left, right, matches_word]
          apply WP.spec_bind (matches_loop_spec hr .Start)
          intro same eq'
          rw [WP.spec_ok, eq']
          rfl

end seedbed_typescript.parser.driver.constructor_word
