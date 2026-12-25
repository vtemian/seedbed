import Spec.TypeScript.Full.ReadSigned
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.SignedEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.signed

open Spec.TypeScript

private theorem record_error {s t : full.Parser} {e : error.ParseError} {v : Full.Node}
    {stop : Nat} {tr : Initial.Derivation} {answer : Initial.Reply Full.Node}
    (post : full.FailurePost s t e (.hit v stop tr)) : full.FailurePost s t e answer := by
  cases e
  case TooLarge => exact post
  all_goals simp [full.FailurePost] at post

theorem record_at_spec {s : full.Parser} {src : Source} {x : token.Token}
    {v : Full.Node} {c : full.Context} {k : full.Kind} {marks : List Initial.Mark}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hd : full.decodeNode src (full.decode src s.nodes.val) ⟨x.span, c, k⟩ = some v)
    (hs : v.span = specSpan x.span)
    (quiet : Initial.Derivation.observed ⟨[specToken x], marks⟩ =
      Full.HintReport.atom (specToken x) := by rfl) :
    (do
      let (r, t) ← primary.record s c x k
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue p => ok (core.result.Result.Ok (p, x.span.stop), t)
      | .Break residual =>
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (full.Parsed × Usize) (core.convert.FromSame error.ParseError) residual
        ok (e, t)) ⦃ r out => full.AtPost src s r out
          (.hit v x.span.stop.val ⟨[specToken x], marks⟩) ⦄ := by
  apply WP.spec_bind (primary.record_spec (x := x) (marks := marks) h h32 hd hs quiet)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ext, post⟩
  | Ok p =>
    obtain ⟨_, _, _, hit, rel, tokens⟩ := post
    cases hit
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    refine ⟨ext, _, _, _, rfl, ⟨rfl, rfl, rel.2⟩, tokens⟩

theorem signed_tail_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (sign : token.Token) (kind : full.Kind) (required : token.TokenKind)
    (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (pos : Nat) (owner : Rule) (label : String) (value : Full.Node)
    (hd : full.decodeNode (specSource src.src) (full.decode (specSource src.src) s.nodes.val)
      ⟨sign.span, full.project ctx, kind⟩ = some value)
    (hs : value.span = specSpan sign.span)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    signed_tail src s (full.project ctx) sign (kind, required) ⦃ r out =>
      full.AtPost (specSource src.src) s r out (Full.Read.signedTailReply src.spec ctx pos
        owner label (specToken sign) (specTokenKind required) value) ⦄ := by
  unfold signed_tail Full.Read.signedTailReply
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, show (specToken sign).span.stop = sign.span.stop.val by rfl, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok next =>
    simp only [kind_ne, specScan, Std.bind_ok, type_word.invalid_escape_eq,
      show (specToken next).kind = specTokenKind next.kind by rfl]
    by_cases hk : specTokenKind next.kind = specTokenKind required
    case neg =>
      simp [hk]
      exact ⟨.refl h, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    by_cases he : (!ctx.flags.typeProbe &&
      ((specToken next).flags.fixed || (specToken next).flags.braced)) = true
    · simp only [ite_eq_left he, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    simp only [ite_eq_right he]
    apply WP.spec_bind (primary.record_spec (x := sign) (marks := []) h h32 hd hs)
    rintro ⟨r, t⟩ ⟨ext, post⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ext, record_error post⟩
    | Ok p =>
      obtain ⟨_, _, _, hit, rel, tokens⟩ := post
      cases hit
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      have hv := ext.2.1
      step with trace.Trace.push_entries t.log next hv as ⟨r, log, hl⟩
      rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv', _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from hv))⟩
      · simp only [Std.bind_ok, WP.spec_ok]
        refine ⟨ext.trans (full.Extends.append_log hv' ht), _, _, _, rfl, ⟨rfl, rfl, rel.2⟩, ?_⟩
        simp [ht, tokens, quiet.1, quiet.2]

end seedbed_typescript.parser.signed
