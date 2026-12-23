import Proofs.TypeScript.Parser.DriverTypeAhead
import Spec.TypeScript.Full.PostfixTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix

open Spec.TypeScript

def Form.decode : Form → Full.PostfixForm
  | .Array => .array
  | .Index => .index
  | .Nullable => .nullable
  | .NonNullable => .nonNullable

private theorem follows_spec (src : Slice U8) (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (question : Bool) (hm : ctx.mode = specMode mode)
    (hp : pos.val ≤ (specSource src).length) :
    follows src mode (full.project ctx) pos question ⦃ r => specLex id r =
      Full.postfixFollows (specSource src) ctx pos.val question ⦄ := by
  unfold follows Full.postfixFollows
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Ok next =>
    have seen : Initial.scan (specSource src) pos.val .normal ctx.mode =
        .ok (specToken next) := hs.symm
    apply WP.spec_bind (type_ahead.ahead_spec src mode ctx next hm (Initial.scan_valid seen).1.1.bounds.2)
    intro yes eq
    rw [WP.spec_ok, eq]
    rfl
  | Err e =>
    cases question with
    | false => erw [WP.spec_ok]; rfl
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (type_ahead.malformed_spec src pos e false (mode := ctx.mode) hp hs.symm)
      intro yes eq
      rw [WP.spec_ok, eq]
      rfl

theorem route_spec (src : Slice U8) (mode : token.Mode) (ctx : Initial.Context)
    (x : token.Token) (hm : ctx.mode = specMode mode)
    (hp : x.span.stop.val ≤ (specSource src).length) :
    route src mode (full.project ctx) x ⦃ r => specLex (Option.map Form.decode) r =
      Full.postfixRoute (specSource src) ctx (specToken x) ⦄ := by
  simp only [route, Full.postfixRoute, yield_expression.preceding_line_break_eq, kind_eq,
    Std.bind_ok, decide_eq_true_eq, show (specToken x).kind = specTokenKind x.kind by rfl,
    show (specToken x).span.stop = x.span.stop.val by rfl,
    show specTokenKind .Bang = .bang by rfl, show specTokenKind .Question = .question by rfl,
    show specTokenKind .LeftBracket = .leftBracket by rfl]
  cases (specToken x).precedingLineBreak
  case true => erw [WP.spec_ok]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases bang : specTokenKind x.kind = .bang
  · simp only [ite_eq_left bang, WP.spec_ok]; rfl
  simp only [ite_eq_right bang]
  by_cases question : specTokenKind x.kind = .question
  · simp only [ite_eq_left question]
    apply WP.spec_bind (follows_spec src mode ctx x.span.stop true hm hp)
    intro test eq
    rw [← eq]
    cases test with
    | Err => rw [WP.spec_ok]; rfl
    | Ok yes => cases yes <;> erw [WP.spec_ok] <;> rfl
  simp only [ite_eq_right question]
  by_cases bracket : specTokenKind x.kind = .leftBracket
  case neg => simp only [ite_eq_right bracket, WP.spec_ok]; rfl
  simp only [ite_eq_left bracket]
  apply WP.spec_bind (follows_spec src mode ctx x.span.stop false hm hp)
  intro test eq
  rw [← eq]
  cases test with
  | Err => rw [WP.spec_ok]; rfl
  | Ok yes => cases yes <;> erw [WP.spec_ok] <;> rfl

theorem route_progress {src : Source} {pos : Nat} {ctx : Initial.Context} {x : Token}
    {form : Full.PostfixForm} (hs : Initial.scan src pos .normal ctx.mode = .ok x)
    (hr : Full.postfixRoute src ctx x = .ok (some form)) : pos < x.span.stop := by
  have ne : x.kind ≠ .eof := by
    intro eof
    cases line : x.precedingLineBreak <;> simp [Full.postfixRoute, line, eof] at hr
  exact (Initial.scan_progress hs ne).1

end seedbed_typescript.parser.driver.type_postfix
