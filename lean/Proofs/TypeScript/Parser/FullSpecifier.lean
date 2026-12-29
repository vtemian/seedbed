import Proofs.TypeScript.Parser.FullSpecifierAttempt
import Proofs.TypeScript.Parser.FullSpecifierPublish
import Spec.TypeScript.Full.ReadSpecifierBounds
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.specifier

open Spec.TypeScript

theorem specifier_parts_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (importing : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    specifier_parts src s q ⦃ r out => full.Post (PartRel (specSource src.src)) s r out
      (Full.Read.specifierPartsReply src.spec ctx q.pos.val q.depth.val importing) ⦄ := by
  unfold specifier_parts Full.Read.specifierPartsReply Full.Read.specifierBranches
  apply full.Post.choice (full.Post.tagged (quiet := by cases importing <;> decide)
    (attempt_spec src s q true true ctx hm hc h h32))
  · intro r t hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro t ht vt
  have mt : ctx.mode = specMode t.mode := by rw [ht, hm]
  apply full.Post.choice (full.Post.tagged (quiet := by cases importing <;> decide)
    (attempt_spec src t q false true ctx mt hc vt h32))
  · intro r u hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro u hu vu
  have mu : ctx.mode = specMode u.mode := by rw [hu, mt]
  apply full.Post.choice (full.Post.tagged (quiet := by cases importing <;> decide)
    (attempt_spec src u q true false ctx mu hc vu h32))
  · intro r v hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro v hv vv
  exact full.Post.tagged (quiet := by cases importing <;> decide)
    (attempt_spec src v q false false ctx (by rw [hv, mu]) hc vv h32)

theorem specifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (importing : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (answer : Nat → Initial.Reply Full.Node) (hz : answer 0 = .fail .exhausted)
    (hr : ∀ d, answer (d + 1) = Full.Read.specifierReply src.spec ctx q.pos.val d importing) :
    specifier src s q importing ⦃ r out => full.NodePost (specSource src.src) s r out
      (answer q.depth.val) ⦄ := by
  unfold specifier
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac, hz]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    rw [show q.depth.val = d.val + 1 by scalar_tac, hr, Full.Read.specifierReply]
    step with specifier_parts_spec src s { q with depth := d } importing ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext, ?_⟩
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      have bounds := Full.Read.specifierPartsReply_bounds hit
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hit, hc]
      exact publish_spec ctx importing ext h32 rel bounds tokens

theorem read_import_specifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_import_specifier src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .import_specifier ctx q.pos.val) ⦄ :=
  specifier_spec src s q true ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .import_specifier ctx q.pos.val) rfl
    (fun d => Full.Read.run_import_specifier d)

theorem read_export_specifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_export_specifier src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .export_specifier ctx q.pos.val) ⦄ :=
  specifier_spec src s q false ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .export_specifier ctx q.pos.val) rfl
    (fun d => Full.Read.run_export_specifier d)

theorem parse_import_specifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_import_specifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .import_specifier ctx q.pos.val) ⦄ := by
  rw [parse_import_specifier]
  simpa only [reader.Input.run_plain] using
    read_import_specifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem parse_export_specifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_export_specifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .export_specifier ctx q.pos.val) ⦄ := by
  rw [parse_export_specifier]
  simpa only [reader.Input.run_plain] using
    read_export_specifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.specifier
