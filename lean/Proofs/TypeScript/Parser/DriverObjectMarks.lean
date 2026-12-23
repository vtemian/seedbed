import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverParenReject
import Proofs.TypeScript.Parser.DriverGroupsStart
import Spec.TypeScript.Full.ObjectBounds
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_marks

open Spec.TypeScript

abbrev symbol (ctx : Initial.Context) (k : token.TokenKind) : Option text.Span → Option Full.Node :=
  if specTokenKind k = .question then full.objectQuestion (full.project ctx)
  else full.objectBang (full.project ctx)

def nextMarker (src : Source) (ctx : Initial.Context) (pos : Nat)
    (k : token.TokenKind) (enabled : Bool) : Initial.Reply (Option Full.Node) :=
  match Initial.scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if enabled && t.kind == specTokenKind k then
      let value := if specTokenKind k = .question then Full.Node.inContext ctx t.span .questionToken .nil
        else Full.Node.inContext ctx t.span .exclamationToken .nil
      .hit (some value) t.span.stop {tokens := [t]}
    else .hit none pos {}

theorem marker_spec (src : Slice U8) (s : full.Parser) (pos : Usize) (k : token.TokenKind)
    (enabled : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (bound : pos.val ≤ (specSource src).length) :
    marker src s pos k enabled ⦃ r out =>
      full.Extends s out ∧
      match r with
      | .Err e => e ≠ .Miss ∧ full.FailurePost s out e (nextMarker (specSource src) ctx pos.val k enabled)
      | .Ok pair =>
        ∃ tr, nextMarker (specSource src) ctx pos.val k enabled =
          .hit (symbol ctx k pair.1) pair.2.val tr ∧ pos.val ≤ pair.2.val ∧
          pair.2.val ≤ (specSource src).length ∧ groups.recorded s out tr ⦄ := by
  rw [marker, nextMarker]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    erw [WP.spec_ok]
    exact ⟨.refl h, by intro bad; cases bad, rfl⟩
  | Ok x =>
    have bounds := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    simp only [specScan, kind_eq, Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases accept : (enabled && specTokenKind x.kind == specTokenKind k) = true
    case neg =>
      cases enabled <;> by_cases eq : specTokenKind x.kind = specTokenKind k <;>
        simp [eq] at accept ⊢
      all_goals
        refine ⟨.refl h, {}, ?_, Nat.le_refl _, bound, by simp [groups.recorded]⟩
        unfold symbol
        split <;> rfl
    obtain ⟨he, eq⟩ := Bool.and_eq_true_iff.mp accept
    have same := beq_iff_eq.mp eq
    simp only [he, same, Bool.true_and, beq_self_eq_true, decide_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, push⟩
    rcases push with ⟨rfl, rfl, top⟩ | ⟨rfl, valid, _, tokens⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, by intro bad; cases bad,
        Or.inr (top ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    refine ⟨full.Extends.append_log valid tokens, {tokens := [specToken x]}, ?_, bounds.1,
      bounds.2, by simp [groups.recorded, tokens]⟩
    simp only [symbol]
    split <;> rfl

abbrev fields (ctx : Initial.Context) (m : Marks) :=
  (full.objectQuestion (full.project ctx) m.question, full.objectBang (full.project ctx) m.bang)

variable {src : Slice U8} {s : full.Parser} {pos : Usize} {b : Bool} {ctx : Initial.Context}

private theorem marks_eq :
    Full.objectMarks (specSource src) ctx pos.val b =
      Initial.bindReply (nextMarker (specSource src) ctx pos.val .Question true) fun question p =>
        Initial.bindReply (nextMarker (specSource src) ctx p .Bang b) fun bang q =>
          .hit (question, bang) q {} := by
  have q : nextMarker (specSource src) ctx pos.val .Question true =
      Full.objectQuestion (specSource src) ctx pos.val := by
    unfold nextMarker Full.objectQuestion
    cases Initial.scan (specSource src) pos.val .normal ctx.mode with
    | error => rfl
    | ok x => simp [show specTokenKind .Question = .question by rfl]
  rw [Full.objectMarks, q]
  rfl

theorem read_spec (src : Slice U8) (s : full.Parser) (pos : Usize) (b : Bool) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (h : s.log.Valid)
    (bound : pos.val ≤ (specSource src).length) :
    read src s pos b ⦃ r out =>
      full.Extends s out ∧
      match r with
      | .Err e => e ≠ .Miss ∧ full.FailurePost s out e (Full.objectMarks (specSource src) ctx pos.val b)
      | .Ok m => ∃ tr, Full.objectMarks (specSource src) ctx pos.val b =
          .hit (fields ctx m) m.pos.val tr ∧ pos.val ≤ m.pos.val ∧
          m.pos.val ≤ (specSource src).length ∧ groups.recorded s out tr ⦄ := by
  rw [read, marks_eq]
  apply WP.spec_bind (marker_spec src s pos .Question true ctx hm h bound)
  rintro ⟨r, t⟩ ⟨ext, result⟩
  cases r with
  | Err e =>
    obtain ⟨bad, why⟩ := result
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Std.bind_ok, WP.spec_ok]
    refine ⟨ext, bad, ?_⟩
    cases e
    case Miss => contradiction
    case TooLarge => exact why
    all_goals rw [why]; rfl
  | Ok pair =>
    obtain ⟨question, q⟩ := pair
    obtain ⟨tr, eq, lo, hi, ht⟩ := result
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, eq, Full.import_bind_hit]
    apply WP.spec_bind (marker_spec src t q .Bang b ctx (hm.trans (congrArg specMode ext.1.symm))
      ext.2.1 hi)
    rintro ⟨a, u⟩ ⟨more, answer⟩
    have grow := ext.trans more
    cases a with
    | Err e =>
      obtain ⟨bad, why⟩ := answer
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Std.bind_ok, WP.spec_ok]
      refine ⟨grow, bad, ?_⟩
      cases e
      case Miss => contradiction
      case TooLarge => exact why
      all_goals rw [why]; rfl
    | Ok item =>
      obtain ⟨bang, stop⟩ := item
      obtain ⟨last, hit, advance, upper, seen⟩ := answer
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      refine ⟨grow, tr.append last, ?_, lo.trans advance, upper, groups.recorded_append ht seen⟩
      rw [hit]
      simp only [Initial.bindReply, Initial.prependReply, Initial.Derivation.append, List.append_nil]
      rfl

end seedbed_typescript.parser.driver.object_marks
