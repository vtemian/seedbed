import Proofs.TypeScript.Parser.DriverArrowKind
import Spec.TypeScript.Full.IndexLook
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.index_signature

open Spec.TypeScript

private theorem delimiter_eq (k : token.TokenKind) :
    delimiter k = ok (Full.indexDelimiter (specTokenKind k)) := by
  simp only [delimiter, kind_eq, Std.bind_ok, Full.indexDelimiter,
    show specTokenKind .Colon = .colon by rfl, show specTokenKind .Comma = .comma by rfl]
  by_cases c : specTokenKind k = .colon <;> by_cases m : specTokenKind k = .comma <;> simp [c, m]

private theorem mark_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (x : token.Token) :
    mark src mode x = ok (Full.indexMark src.spec ctx (specToken x)) := by
  simp only [mark, Full.indexMark, delimiter_eq, Std.bind_ok,
    show (specToken x).kind = specTokenKind x.kind by rfl]
  cases Full.indexDelimiter (specTokenKind x.kind) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, kind_ne, Std.bind_ok,
      show specTokenKind .Question = .question by rfl]
    by_cases q : specTokenKind x.kind = .question
    case neg => simp [q]
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src x.span.stop .Normal mode)
    simp only [specGoal, ← hm] at hs
    simp only [ite_eq_left q, Bool.false_eq_true, ↓reduceIte, eq, Std.bind_ok,
      show (specToken x).span.stop = x.span.stop.val by rfl, ← hs]
    cases item with
    | Err => rfl
    | Ok value =>
      simp only [specScan, kind_eq,
        show (specToken value).kind = specTokenKind value.kind by rfl,
        show specTokenKind .RightBracket = .rightBracket by rfl]
      cases Full.indexDelimiter (specTokenKind value.kind) <;>
        by_cases right : specTokenKind value.kind = .rightBracket <;> simp [right]

private theorem following_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (modded : Bool) (pos : Usize) :
    following src mode (full.project ctx) modded pos =
      ok (Full.indexFollowing src.spec ctx modded pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [following, eq, Std.bind_ok, Full.indexFollowing, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, arrow_probe.name_eq, mark_eq src mode ctx hm, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases modded <;> cases Full.arrowName ctx (specTokenKind x.kind) <;> rfl

private theorem first_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (pos : Usize) :
    first src mode (full.project ctx) pos = ok (Full.indexFirst src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [first, eq, Std.bind_ok, Full.indexFirst, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, arrow_probe.name_eq, modifier.modifier_kind_eq, kind_eq,
      following_eq src mode ctx hm, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .Ellipsis = .ellipsis by rfl,
      show specTokenKind .RightBracket = .rightBracket by rfl]
    by_cases dots : specTokenKind x.kind = .ellipsis
    · simp [dots]
    by_cases right : specTokenKind x.kind = .rightBracket
    · simp [right]
    cases (Full.modifierSelect (specTokenKind x.kind)).isSome <;>
      cases Full.arrowName ctx (specTokenKind x.kind) <;> simp [dots, right]

theorem ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (q : full.Request) (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    ahead src mode q = ok (Full.indexLook src.spec ctx q.pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src q.pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [ahead, eq, Std.bind_ok, Full.indexLook, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, hc, kind_eq, first_eq src mode ctx hm, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl]
    by_cases left : specTokenKind x.kind = .leftBracket <;> simp [left]

end seedbed_typescript.parser.driver.index_signature
