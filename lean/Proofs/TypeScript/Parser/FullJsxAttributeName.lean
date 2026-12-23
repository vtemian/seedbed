import Proofs.TypeScript.Parser.FullJsxWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_word

open Spec.TypeScript

private theorem attribute_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    attribute_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Full.jsxAttributeIdentifierReply ctx q.pos.val
        (Initial.scan (specSource src) q.pos.val .jsxTag ctx.mode)) ⦄ := by
  unfold attribute_identifier
  rw [Full.jsxAttributeIdentifierReply, hm, hc]
  step with jsx_identifier_spec src s q.pos false as ⟨r, hr⟩
  cases r with
  | Err e =>
    obtain ⟨reason, he, post⟩ := hr
    simp [he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, post⟩
  | Ok x =>
    simp only [WordPost] at hr
    have bounds := primary.scanned_bounds (x := x) (Full.jsxWordReply_hit hr).1
    rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    refine primary.record_spec (x := x) h h32 ?_ rfl
    rw [full.decodeNode, ite_eq_left bounds]; rfl

theorem parse_jsx_attribute_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_attribute_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_attribute_name ctx q.pos.val) ⦄ := by
  unfold parse_jsx_attribute_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨mode, log, nodes⟩ := s
    cases mode
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
      simp [hd, Full.run_jsx_attribute_name, Full.jsxAttributeNameReply, hm, specMode]
      exact ⟨.refl h, rfl, rfl⟩
    let s : full.Parser := ⟨.Tsx, log, nodes⟩
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.run_jsx_attribute_name, Full.jsxAttributeNameReply,
      ite_eq_left (show ctx.mode = .tsx from hm)]
    step with parse_jsx_namespaced_name_spec src s { q with depth := d } ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      simp only [WP.spec_ok]
      rw [hit]
      exact ⟨ext, v, stop,
        { tr with marks := ⟨.jsx_attribute_name, "namespace", q.pos.val, stop⟩ :: tr.marks },
        rfl, rel, tokens⟩
    | Err e =>
      cases e
      case Miss =>
        rw [post.2, Initial.markReply, Initial.choiceReply]
        have mode : ctx.mode = specMode t.mode := by rw [ext.1, hm]
        apply WP.spec_mono (attribute_identifier_spec src t q ctx mode hc ext.2.1 h32)
        rintro ⟨_, _⟩ retryPost
        exact full.Post.retry ext post.1 retryPost
      case TooLarge =>
        simp only [WP.spec_ok]
        exact ⟨ext, post⟩
      all_goals
        simp only [WP.spec_ok]
        refine ⟨ext, ?_⟩
        rw [post]
        rfl

end seedbed_typescript.parser.jsx_word
