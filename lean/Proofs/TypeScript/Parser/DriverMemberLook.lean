import Proofs.TypeScript.Parser.DriverYieldLex
import Proofs.TypeScript.Parser.FullModifierWord
import Proofs.TypeScript.Parser.FullAccessName
import Spec.TypeScript.Full.MemberLook
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member_look

open Spec.TypeScript

private theorem direct_eq (k : token.TokenKind) :
    direct k = ok (Full.memberDirect (specTokenKind k)) := by
  cases k <;> rfl

theorem literal_eq (item : token.Token) :
    literal item.kind = ok (Full.memberLiteral (specToken item)) := by
  simp only [literal, named.property_word_eq, Std.bind_ok, Full.memberLiteral,
    show (specToken item).kind = specTokenKind item.kind by rfl]
  cases Full.propertyWord (specToken item) <;> cases item.kind <;> rfl

private theorem after_eq (item : token.Token) :
    after item = ok (Full.afterMemberName (specToken item)) := by
  have line (tk : token.TokenKind) :
      (specToken { item with kind := tk }).precedingLineBreak = (specToken item).precedingLineBreak := rfl
  simp only [after, yield_expression.preceding_line_break_eq, line, Full.afterMemberName,
    Initial.insertion, show (specToken item).kind = specTokenKind item.kind by rfl]
  cases item.kind <;> simp only [Std.bind_ok] <;> cases (specToken item).precedingLineBreak <;> rfl

private theorem last_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (seen : Bool) (x : token.Token) (hm : ctx.mode = specMode mode) :
    last src mode seen x = ok (Full.memberLast src.spec ctx seen (specToken x)) := by
  simp only [last, Full.memberLast, literal_eq, Std.bind_ok]
  cases Full.memberLiteral (specToken x) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, kind_eq, after_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl]
    by_cases hk : specTokenKind x.kind = .leftBracket <;> cases seen <;> simp [hk]
  | true =>
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src x.span.stop .Normal mode)
    simp only [specGoal, ← hm] at hs
    simp only [↓reduceIte, eq, Std.bind_ok,
      show (specToken x).span.stop = x.span.stop.val by rfl, ← hs]
    cases item with
    | Err => rfl
    | Ok value => exact after_eq value

private theorem loop_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (seen : Bool) (hm : ctx.mode = specMode mode) (fuel : Nat)
    (room : src.spec.bytes.length - pos.val < fuel) :
    ahead_loop mode src.src src.entry src.ahead src.javascript pos seen =
      ok (Full.memberLook src.spec ctx seen pos.val fuel) := by
  induction fuel generalizing pos seen with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
    simp only [specGoal, ← hm] at hs
    rw [ahead_loop, eq, Std.bind_ok, Full.memberLook, Full.memberWords, ← hs]
    cases item with
    | Err => rfl
    | Ok x =>
      have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x) := hs.symm
      simp only [specScan, direct_eq, modifier.modifier_kind_eq, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl,
        show (specToken x).span.stop = x.span.stop.val by rfl]
      cases m : (Full.modifierSelect (specTokenKind x.kind)).isSome with
      | false =>
        cases seen <;> cases Full.memberDirect (specTokenKind x.kind) <;>
          first | rfl | exact last_eq src mode ctx _ x hm
      | true =>
        have ne : (specToken x).kind ≠ .eof := by
          intro h
          change specTokenKind x.kind = .eof at h
          rw [h] at m
          contradiction
        have step := reader.scan_progress scan ne
        have remaining := Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1)
          (Nat.le_of_lt_succ room)
        have tail := ih x.span.stop true remaining
        rw [Full.memberLook] at tail
        have same : ahead_loop mode src.src src.entry src.ahead src.javascript x.span.stop true =
            ok (Full.memberWords src.spec ctx true x.span.stop.val fuel) := by
          cases hnext : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes x.span.stop.val .normal with
          | ok => rw [hnext] at tail; exact tail
          | error =>
            rw [hnext] at tail
            cases fuel with
            | zero => exact tail
            | succ n => rw [Full.memberWords, hnext]; exact tail
        cases seen <;> cases Full.memberDirect (specTokenKind x.kind) <;>
          first | rfl | exact same

theorem ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    ahead src mode pos = ok (Full.memberAhead src.spec ctx pos.val) :=
  loop_eq src mode ctx pos false hm _ (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.member_look
