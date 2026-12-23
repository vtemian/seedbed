import Proofs.TypeScript.Parser.FullImportTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.clause

open Spec.TypeScript

def BindingsRel (src : Source) (out : full.Parser) (p : Bindings)
    (v : Option Full.Node × Option Full.Node) (stop : Nat) : Prop :=
  stop = p.stop.val ∧
    full.resolveOptional (full.decode src out.nodes.val) p.«name» = some v.1 ∧
    full.resolveOptional (full.decode src out.nodes.val) p.named = some v.2

theorem import_bindings_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    import_bindings src s q ⦃ r out => full.Post (BindingsRel (specSource src)) s r out
      (Full.importBindingsReply (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  unfold import_bindings Full.importBindingsReply
  apply WP.spec_bind (primary.parse_identifier_reference_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  have mode : ctx.mode = specMode t.mode := by rw [ext.1, hm]
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      apply WP.spec_bind (parse_named_bindings_spec src t q ctx mode hc ext.2.1 h32)
      rintro ⟨r, out⟩ ⟨more, result⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine ⟨ext.trans more, ?_⟩
        cases e
        case Miss => exact ⟨result.1.trans post.1, by rw [result.2]; rfl⟩
        case TooLarge => exact result
        all_goals rw [result]; rfl
      | Ok names =>
        obtain ⟨v, stop, tr, hit, rel, tokens⟩ := result
        simp [core.result.Result.Insts.CoreOpsTry.branch, hit]
        exact ⟨ext.trans more, (none, some v), stop, tr, rfl,
          ⟨rel.1, rfl, congrArg (Option.map some) rel.2.2⟩, by simpa [post.1] using tokens⟩
    all_goals simp only [WP.spec_ok]
    case TooLarge => exact ⟨ext, post⟩
    all_goals exact ⟨ext, by rw [post]; rfl⟩
  | Ok defaultName =>
    obtain ⟨v, next, first, hit, ⟨rfl, _, child⟩, tokens⟩ := post
    rw [hit]
    apply WP.spec_bind (default_tail_spec src t { q with pos := defaultName.span.stop }
      ctx mode hc ext.2.1 h32)
    rintro ⟨r, out⟩ ⟨more, result⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext.trans more, ?_⟩
      cases e
      case Miss => exact False.elim (Full.importTailReply_committed result.2)
      case TooLarge => exact result
      all_goals rw [result]; rfl
    | Ok tail =>
      obtain ⟨id, pos⟩ := tail
      obtain ⟨names, stop, rest, found, rel, last⟩ := result
      change Full.importTailReply (specSource src) ctx defaultName.span.stop.val q.depth.val =
        .hit names stop rest at found
      simp [core.result.Result.Insts.CoreOpsTry.branch, found]
      have key := child.grow (b := out) more.2.2.1
      refine ⟨ext.trans more, (some v, names), stop, first.append rest, rfl,
        ⟨rel.1, congrArg (Option.map some) key, rel.2⟩, ?_⟩
      simp [last, tokens, Initial.Derivation.append]

end seedbed_typescript.parser.clause
