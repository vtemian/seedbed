import Proofs.TypeScript.Parser.FullSpecifierName
import Proofs.TypeScript.Parser.FullRaw
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.specifier

open Spec.TypeScript

def AliasRel (src : Source) (out : full.Parser) (p : full.Parsed × token.Token × full.Parsed)
    (v : Full.Node × Token × Full.Node) (stop : Nat) : Prop :=
  full.Means src out p.1.id v.1 ∧ NameRel src out p.2 v.2 stop

theorem alias_names_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (required : Bool)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    alias_names src s q required ⦃ r out => full.RawPost (AliasRel (specSource src)) s r out
      (Full.aliasNamesReply (specSource src) ctx q.pos.val q.depth.val required) ⦄ := by
  unfold alias_names Full.aliasNamesReply
  apply WP.spec_bind (named.parse_module_export_name_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨ext, ?_⟩
    cases e
    case Miss => rw [post.2]; rfl
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok key =>
    obtain ⟨v, next, first, hit, ⟨rfl, _, child⟩, tokens⟩ := post
    have mode : ctx.mode = specMode t.mode := by rw [ext.1, hm]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hit]
    step as ⟨item, hi⟩
    simp only [specGoal] at hi
    rw [mode, ← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨ext, rfl⟩
    | Ok marker =>
      simp only [kind_ne, Std.bind_ok, specScan,
        show (specToken marker).kind = specTokenKind marker.kind by rfl,
        show specTokenKind .KwAs = .kwAs by rfl]
      by_cases hk : specTokenKind marker.kind = .kwAs
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
        exact ⟨ext, rfl⟩
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, hc,
        type_word.invalid_escape_eq, Std.bind_ok,
        show (specToken marker).span.stop = marker.span.stop.val by rfl]
      cases hr : required <;> simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      case' true =>
        by_cases he : (!ctx.flags.typeProbe &&
          ((specToken marker).flags.fixed || (specToken marker).flags.braced)) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨ext, rfl⟩
        simp only [ite_eq_right he]
      all_goals
        step with trace.Trace.trace_push_spec t.log marker ext.2.1 as ⟨u, log, hl⟩
        rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have app := full.Extends.append_log (s := t) hv ht
        have targetSpec := specifier_name_spec src { t with log }
          ⟨marker.span.stop, q.depth, full.project ctx⟩ required ctx mode rfl hv h32
        rw [hr] at targetSpec
        apply WP.spec_bind targetSpec
        rintro ⟨r, out⟩ ⟨more, post⟩
        have grow := app.trans more
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          refine ⟨ext.trans grow, ?_⟩
          cases e
          case Miss => rw [post.2]; rfl
          case TooLarge => exact post
          all_goals rw [post]; rfl
        | Ok pair =>
          obtain ⟨target, stop, last, hname, rel, trace⟩ := post
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
          rw [hname]
          refine ⟨ext.trans grow, (v, target), stop, _, rfl,
            ⟨child.grow (b := out) grow.2.2.1, rel⟩, ?_⟩
          simpa [ht, tokens, Initial.Derivation.append] using trace

end seedbed_typescript.parser.specifier
