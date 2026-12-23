import Proofs.TypeScript.Parser.FullNamespaceName
import Spec.TypeScript.Full.SpecifierNameRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.specifier

open Spec.TypeScript

def NameRel (src : Source) (out : full.Parser) (p : token.Token × full.Parsed)
    (v : Token × Full.Node) (stop : Nat) : Prop :=
  specToken p.1 = v.1 ∧ full.NodeRel src out p.2 v.2 stop

theorem specifier_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (required : Bool)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    specifier_name src s q required ⦃ r out => full.Post (NameRel (specSource src)) s r out
      (Full.specifierNameReply (specSource src) ctx q.pos.val q.depth.val required) ⦄ := by
  unfold specifier_name Full.specifierNameReply
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, hc, namespace_word.allowed_name_eq, Std.bind_ok, ↓reduceIte]
    cases required <;> simp only [Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte]
    case' true =>
      cases (Full.moduleNameToken (specToken x) || (specToken x).kind == .eof)
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, error.cut]
    all_goals
      apply WP.spec_bind (named.parse_module_export_name_spec src s q ctx hm hc h h32)
      rintro ⟨r, out⟩ ⟨ext, post⟩
      cases r with
      | Err e =>
        cases e <;> simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> refine ⟨ext, ?_⟩
        case Miss =>
          rw [post.2]
          first | exact ⟨post.1, rfl⟩ | rfl
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok p =>
        obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
        simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch, hit, Initial.cutReply]
        exact ⟨ext, (specToken x, v), stop, tr, rfl, ⟨rfl, rel⟩, tokens⟩

end seedbed_typescript.parser.specifier
