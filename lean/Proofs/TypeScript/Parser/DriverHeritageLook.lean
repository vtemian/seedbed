import Proofs.TypeScript.Parser.DriverConstructor
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.HeritageElementRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.heritage_look

open Spec.TypeScript

private theorem ordinary_eq (ctx : Initial.Context) (k : token.TokenKind) :
    ordinary (full.project ctx) k = ok (Full.heritageOrdinary ctx (specTokenKind k)) := by
  simp only [ordinary, constructor.lead_eq, kind_eq, Std.bind_ok, decide_eq_true_eq]
  cases k <;> simp only [Std.bind_ok] <;> try rfl
  have eof : Initial.NameRole.ordinary.accepts .eof = false := by decide +kernel
  simp [specTokenKind, Full.heritageOrdinary, Full.primaryLead, eof]

private theorem object_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    object src mode pos = ok (Full.heritageObject src.spec ctx pos.val) := by
  obtain ⟨first, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [object, eq, Full.heritageObject, ← hs]
  cases first with
  | Err => rw [Std.bind_ok]; rfl
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .RightBrace = .rightBrace by rfl]
    by_cases close : specTokenKind right.kind = .rightBrace
    case neg => simp [close]
    obtain ⟨after, ha, seen⟩ :=
      file.result_of_spec (reader.scan_doc_spec src right.span.stop .Normal mode)
    simp only [specGoal, ← hm] at seen
    simp only [ite_eq_left close, Bool.false_eq_true, ↓reduceIte, ha, Std.bind_ok,
      show (specToken right).span.stop = right.span.stop.val by rfl, ← seen]
    cases after with
    | Err => rfl
    | Ok next =>
      simp only [specScan, show (specToken next).kind = specTokenKind next.kind by rfl]
      cases next.kind <;> rfl

private theorem name_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    «name» src mode ctx.flags.allowIn pos = ok (Full.heritageName src.spec ctx pos.val) := by
  obtain ⟨next, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [«name», eq, Full.heritageName, ← hs]
  cases next with
  | Err => rw [Std.bind_ok]; rfl
  | Ok x =>
    simp only [specScan, Std.bind_ok, yield_expression.expression_start_eq src mode ctx x hm]
    cases Full.startsExpressionAt src.spec ctx (specToken x) <;> rfl

def Answer (pos : Nat) : core.result.Result Bool error.ParseError → Initial.Reply Unit
  | .Ok true => .hit () pos {}
  | .Ok false => .fail .miss
  | .Err (.Lexical e) => .fail (.lexical (specLexError e))
  | .Err _ => .fail .miss

theorem ahead_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    ahead src mode q ⦃ r => Answer q.pos.val r =
      Full.heritageStartReply src.spec ctx q.pos.val ∧
        ∀ e, r = .Err e → ∃ d, e = .Lexical d ⦄ := by
  rw [ahead, Full.heritageStartReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal mode)
  intro x hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases x with
  | Err e =>
    erw [WP.spec_ok]
    refine ⟨rfl, ?_⟩
    intro err eq
    cases eq
    exact ⟨_, rfl⟩
  | Ok t =>
    simp only [specScan, hc, ordinary_eq, Std.bind_ok,
      show (specToken t).kind = specTokenKind t.kind by rfl,
      show (specToken t).span.stop = t.span.stop.val by rfl]
    cases Full.heritageOrdinary ctx (specTokenKind t.kind) with
    | true => simp [Answer]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show specTokenKind .LeftBrace = .leftBrace by rfl,
        show specTokenKind .KwImplements = .kwImplements by rfl]
      by_cases object : specTokenKind t.kind = .leftBrace
      · simp only [ite_eq_left object, object_eq src mode ctx _ hm, Std.bind_ok]
        cases Full.heritageObject src.spec ctx t.span.stop.val <;> simp [Answer]
      have flag : (full.project ctx).allow_in = ctx.flags.allowIn := rfl
      by_cases key : specTokenKind t.kind = .kwImplements
      · simp only [ite_eq_right object, ite_eq_left key, flag, name_eq src mode ctx _ hm, Std.bind_ok]
        cases Full.heritageName src.spec ctx t.span.stop.val <;> simp [Answer]
      simp [object, key, Answer]

end seedbed_typescript.parser.driver.heritage_look
