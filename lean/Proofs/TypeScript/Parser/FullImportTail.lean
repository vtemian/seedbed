import Proofs.TypeScript.Parser.FullModuleChoice
import Proofs.TypeScript.Parser.FullNamedEntry
import Spec.TypeScript.Full.ImportClauseRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.clause

open Spec.TypeScript

def TailRel (src : Source) (out : full.Parser) (p : Option full.NodeId × Usize)
    (v : Option Full.Node) (stop : Nat) : Prop :=
  stop = p.2.val ∧ full.resolveOptional (full.decode src out.nodes.val) p.1 = some v

theorem default_tail_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    default_tail src s q ⦃ r out => full.Post (TailRel (specSource src)) s r out
      (Full.importTailReply (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  unfold default_tail Full.importTailReply
  apply WP.spec_bind (named_list.named_comma_spec src s q.pos ctx hm h)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    cases e <;> simp only [WP.spec_ok]
    case Miss =>
      rw [post.2]
      exact ⟨ext, none, q.pos.val, {}, rfl, ⟨rfl, rfl⟩, by simp [post.1]⟩
    case TooLarge => exact ⟨ext, post⟩
    all_goals exact ⟨ext, by rw [post]; rfl⟩
  | Ok pos =>
    obtain ⟨_, _, first, hit, ⟨rfl, rfl⟩, tokens⟩ := post
    have mode : ctx.mode = specMode t.mode := by rw [ext.1, hm]
    rw [hit]
    apply WP.spec_bind (parse_named_bindings_spec src t { q with pos } ctx mode hc ext.2.1 h32)
    rintro ⟨r, out⟩ ⟨more, post⟩
    cases r with
    | Err e =>
      cases e <;> simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
          refine ⟨ext.trans more, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok p =>
      obtain ⟨v, stop, rest, found, rel, last⟩ := post
      change Initial.run Full.grammar (specSource src) q.depth.val .named_bindings ctx pos.val =
        .hit v stop rest at found
      simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch, found, Initial.cutReply]
      refine ⟨ext.trans more, some v, stop, first.append rest, rfl,
        ⟨rel.1, congrArg (Option.map some) rel.2.2⟩, ?_⟩
      simp [last, tokens, Initial.Derivation.append]

end seedbed_typescript.parser.clause
