import Proofs.TypeScript.Parser.DriverArrowKind
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_probe

open Spec.TypeScript

def readFollowing :
    core.result.Result (token.TokenKind × Option token.TokenKind) error.LexError →
      Except Diagnostic (TokenKind × Option TokenKind)
  | .Err e => .error (specLexError e)
  | .Ok (next, after) => .ok (specTokenKind next, after.map specTokenKind)

def readDecision : core.result.Result Decision error.LexError → Except Diagnostic Full.ArrowDecision
  | .Err e => .error (specLexError e)
  | .Ok d => .ok d.decode

theorem following_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (marker : token.TokenKind) (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    following src mode pos marker ⦃ r => readFollowing r =
      Full.arrowFollowingTokens (specSource src) ctx pos.val (specTokenKind marker) ⦄ := by
  unfold following Full.arrowFollowingTokens
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      readFollowing, specScan]
  | Ok next =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, kind_eq,
      decide_eq_true_eq, specScan, show (specToken next).kind = specTokenKind next.kind by rfl,
      show (specToken next).span.stop = next.span.stop.val by rfl]
    by_cases same : specTokenKind next.kind = specTokenKind marker
    case neg =>
      rw [ite_eq_right same, ite_eq_right same, WP.spec_ok]
      rfl
    simp only [ite_eq_left same]
    apply WP.spec_bind (scanner.scan_correct src next.span.stop .Normal mode)
    intro after ha
    simp only [specGoal, ← hm] at ha
    rw [← ha]
    cases after with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        readFollowing, specScan]
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      rfl

theorem tsx_after_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    tsx_after src mode pos ⦃ r => readDecision r = Full.tsxArrowAfter (specSource src) ctx pos.val ⦄ := by
  unfold tsx_after Full.tsxArrowAfter
  apply WP.spec_bind (following_spec src mode pos .KwExtends ctx hm)
  intro pair h
  rw [show specTokenKind .KwExtends = .kwExtends by rfl] at h
  rw [← h]
  cases pair with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      readFollowing, readDecision]
  | Ok value =>
    obtain ⟨next, bound⟩ := value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, type_tail_eq, Std.bind_ok,
      WP.spec_ok, readDecision, decode_encode, readFollowing]

theorem paren_at_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    paren_at src mode (full.project ctx) pos ⦃ r =>
      readDecision r = Full.parenArrowAt (specSource src) ctx pos.val ⦄ := by
  unfold paren_at Full.parenArrowAt
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      readDecision, specScan]
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, kind_eq, property_eq, Std.bind_ok,
      decide_eq_true_eq, specScan, show (specToken first).kind = specTokenKind first.kind by rfl,
      show (specToken first).span.stop = first.span.stop.val by rfl,
      show specTokenKind .RightParen = .rightParen by rfl]
    by_cases close : specTokenKind first.kind = .rightParen
    · simp only [ite_eq_left close]
      apply WP.spec_bind (scanner.scan_correct src first.span.stop .Normal mode)
      intro next result
      simp only [specGoal, ← hm] at result
      rw [← result]
      cases next with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          readDecision, specScan]
      | Ok t =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, empty_eq, Std.bind_ok,
          WP.spec_ok, readDecision, decode_encode, specScan,
          show (specToken t).kind = specTokenKind t.kind by rfl]
    simp only [ite_eq_right close]
    cases Initial.NameRole.property.accepts (specTokenKind first.kind)
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, other_eq, Std.bind_ok, WP.spec_ok,
        readDecision, decode_encode]
    simp only [↓reduceIte]
    apply WP.spec_bind (following_spec src mode first.span.stop .Question ctx hm)
    intro pair h
    rw [show specTokenKind .Question = .question by rfl] at h
    rw [← h]
    cases pair with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        readFollowing, readDecision]
    | Ok value =>
      obtain ⟨next, after⟩ := value
      simp only [core.result.Result.Insts.CoreOpsTry.branch, named_eq, Std.bind_ok,
        WP.spec_ok, readDecision, decode_encode, readFollowing]

end seedbed_typescript.parser.driver.arrow_probe
