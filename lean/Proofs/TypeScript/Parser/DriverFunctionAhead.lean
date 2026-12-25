import Proofs.TypeScript.Parser.DriverFunctionStar
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript


theorem async_ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    async_ahead src mode pos = ok (Full.functionAsyncAhead src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [async_ahead, eq, Std.bind_ok, Full.functionAsyncAhead, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .KwAsync = .kwAsync by rfl]
    by_cases h : specTokenKind x.kind = .kwAsync
    case neg => simp [h]
    simp only [ite_eq_left h, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src x.span.stop .Normal mode)
    simp only [specGoal, ← hm] at hs
    rw [eq, Std.bind_ok, ← hs]
    cases item with
    | Err => rfl
    | Ok k =>
      simp only [specScan, kind_eq, Std.bind_ok, yield_expression.preceding_line_break_eq,
        show (specToken k).kind = specTokenKind k.kind by rfl,
        show specTokenKind .KwFunction = .kwFunction by rfl]
      by_cases good : specTokenKind k.kind = .kwFunction <;> simp [good]

theorem word_unmarked {src : Full.Read.Input} {ctx : Initial.Context} {pos q : Nat} {t : Token}
    {k : TokenKind} {tr : Initial.Derivation}
    (hit : Full.importWord src ctx pos k = .hit t q tr) : tr.marks = [] := by
  unfold Full.importWord at hit
  split at hit
  · cases hit
  split at hit
  · split at hit <;> cases hit
    rfl
  cases hit

theorem async_word_committed {src : Full.Read.Input} {ctx : Initial.Context} {pos p : Nat}
    {t : Token} {tr : Initial.Derivation}
    (yes : Full.functionAsyncAhead src ctx pos = true)
    (hit : Full.importWord src ctx pos .kwAsync = .hit t p tr) :
    Full.importWord src ctx p .kwFunction ≠ .fail .miss := by
  unfold Full.functionAsyncAhead at yes
  unfold Full.importWord at hit
  cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [hs] at yes
  | ok kw =>
    by_cases isAsync : kw.kind = .kwAsync
    case neg => simp [hs, isAsync] at yes
    simp only [hs, ite_eq_left isAsync] at yes hit
    split at hit <;> cases hit
    unfold Full.importWord
    cases he : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => simp [he] at yes
    | ok word =>
      simp [he] at yes
      simp only [ite_eq_left yes.1]
      split <;> simp

end seedbed_typescript.parser.driver.functions
