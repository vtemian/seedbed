import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullNamespaceName
import Proofs.TypeScript.Parser.FullLeaves
import Spec.TypeScript.Full.ModulePathRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_path

open Spec.TypeScript

private theorem word_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    word src s q ⦃ r out => full.NodePost src.spec s r out
      (Full.moduleWordReply src.spec ctx q.pos.val q.depth.val) ⦄ := by
  rw [word, Full.moduleWordReply]
  apply WP.spec_bind (primary.read_private_name_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Ok p =>
    obtain ⟨v, _, _, hit, rel, _⟩ := post
    rw [hit]
    erw [WP.spec_ok]
    exact ⟨ext, by simp only [full.FailurePost, rel.2.1, specSpan]⟩
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      apply WP.spec_mono (namespace_word.read_namespace_name_spec src t q false ctx
        (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32)
      rintro ⟨_, _⟩ result
      exact full.Post.retry ext post.1 result
    all_goals erw [WP.spec_ok]; refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl

theorem right_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (item : token.Token) :
    right src s q item ⦃ r out => full.NodePost src.spec s r out
      (Full.moduleRightReply src.spec ctx q.pos.val q.depth.val (specToken item)) ⦄ := by
  rw [right, Full.moduleRightReply]
  apply WP.spec_bind (word_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact False.elim (Full.moduleWord_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨v, _, tr, hit, relation, tokens⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch, hit, relation.1]
    step with token.Token.preceding_line_break_spec item as ⟨b, hb⟩
    subst b
    cases (specToken item).precedingLineBreak
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨ext, _, _, _, rfl, ⟨rfl, relation.2⟩, tokens⟩
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src p.span.stop .Normal t.mode)
    intro peek hn
    simp only [specGoal, ext.1, ← hm] at hn
    rw [← hn]
    cases peek with
    | Err =>
      rw [WP.spec_ok]
      exact ⟨ext, rfl⟩
    | Ok next =>
      have line : next.preceding_line_break = ok (specToken next).precedingLineBreak := by
        have toEq {m : Result Bool} {v : Bool} (hr : m ⦃ r => r = v ⦄) : m = ok v := by
          cases m <;> simp_all
        exact toEq (token.Token.preceding_line_break_spec next)
      simp only [specScan, line, named.property_word_eq, Std.bind_ok]
      cases (specToken next).precedingLineBreak <;> cases Full.propertyWord (specToken next) <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      all_goals first | exact ⟨ext, rfl⟩ | exact ⟨ext, _, _, _, rfl, ⟨rfl, relation.2⟩, tokens⟩

end seedbed_typescript.parser.driver.module_path
