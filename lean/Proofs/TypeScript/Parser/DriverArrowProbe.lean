import Proofs.TypeScript.Parser.DriverArrowGeneric
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_probe

open Spec.TypeScript

def DecisionPost (pos : Nat) (r : core.result.Result Decision error.ParseError)
    (answer : Initial.Reply Full.ArrowDecision) : Prop :=
  match r with
  | .Ok d => answer = .hit d.decode pos {}
  | .Err .Miss => answer = .fail .miss
  | .Err (.Lexical e) => answer = .fail (.lexical (specLexError e))
  | .Err _ => False

private theorem probe_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (pos : Nat)
    (ctx : Initial.Context) (left : token.Token) (generic : Bool) (hm : ctx.mode = specMode mode) :
    probe src mode (full.project ctx) left generic ⦃ r => DecisionPost pos r
      (Full.arrowProbeReply src.spec ctx pos generic (.ok (specToken left))) ⦄ := by
  cases generic with
  | false =>
    simp only [probe, kind_ne, Full.arrowProbeReply, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases start : specTokenKind left.kind = .leftParen
    case neg =>
      simp only [ite_eq_right start, ↓reduceIte, WP.spec_ok]
      rfl
    simp only [ite_eq_left start, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (paren_at_spec src mode left.span.stop ctx hm)
    intro answer h
    rw [← h]
    cases answer <;> rw [WP.spec_ok] <;> rfl
  | true =>
    simp only [probe, kind_ne, Full.arrowProbeReply, Std.bind_ok, ↓reduceIte,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl,
      show specTokenKind .Less = .less by rfl]
    by_cases start : specTokenKind left.kind = .less
    case neg =>
      simp only [ite_eq_right start, ↓reduceIte, WP.spec_ok]
      rfl
    simp only [ite_eq_left start, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (generic_at_spec src mode left.span.stop ctx hm)
    intro answer h
    rw [← h]
    cases answer <;> rw [WP.spec_ok] <;> rfl

theorem decide_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync generic : Bool)
    (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    decide src mode q isAsync generic ⦃ r => DecisionPost q.pos.val r
      (Full.arrowDecisionReply src.spec ctx q.pos.val isAsync generic) ⦄ := by
  unfold decide Full.arrowDecisionReply
  rw [hc]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e => cases isAsync <;> rw [WP.spec_ok] <;> rfl
  | Ok first =>
    cases isAsync
    case false => exact probe_spec src mode q.pos.val ctx first generic hm
    simp only [specScan, kind_ne, Std.bind_ok, ↓reduceIte,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show (specToken first).span.stop = first.span.stop.val by rfl,
      show specTokenKind .KwAsync = .kwAsync by rfl]
    by_cases kw : specTokenKind first.kind = .kwAsync
    case neg =>
      simp only [ite_eq_right kw, ↓reduceIte, WP.spec_ok]
      rfl
    simp only [ite_eq_left kw, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src first.span.stop .Normal mode)
    intro second hn
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases second with
    | Err e =>
      rw [WP.spec_ok]
      rfl
    | Ok left =>
      simp only [specScan, yield_expression.preceding_line_break_eq, Std.bind_ok]
      cases (specToken left).precedingLineBreak
      · exact probe_spec src mode q.pos.val ctx left generic hm
      · simp only [↓reduceIte, WP.spec_ok]
        rfl

end seedbed_typescript.parser.driver.arrow_probe
