import Proofs.TypeScript.Parser.FullHeads
import Spec.TypeScript.Full.ReadNamedEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named

open Spec.TypeScript

theorem read_export_string_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_export_string src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.moduleExportString.read ctx q.pos.val
        (Full.Read.scan src.spec q.pos.val .normal ctx.mode)) ⦄ := by
  unfold read_export_string
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, hc, Full.Read.scan, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have hb := reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm
    have hx : specTokenKind x.kind = (specToken x).kind := rfl
    have ht : specTokenKind .StringLiteral = Full.moduleExportString.token := rfl
    simp only [kind_eq, Std.bind_ok, ht, hx, decide_eq_true_eq, specScan, Full.Leaf.read]
    by_cases hk : (specToken x).kind = Full.moduleExportString.token
    · simp only [ite_eq_left hk, Full.Leaf.hit]
      exact primary.record_spec (v := .inContext ctx (specSpan x.span) .stringLiteral
        (Full.stringFields (specToken x))) h h32
        (by rw [full.decodeNode, ite_eq_left hb]; rfl) rfl
    · simp only [ite_eq_right hk, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩

theorem read_module_export_name_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_module_export_name src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .module_export_name ctx q.pos.val) ⦄ := by
  unfold read_module_export_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.Read.run_module_export_name, Full.Read.moduleExportNameReply]
    step with keyword_head.read_identifier_or_keyword_spec src s { q with depth := d } ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      simp only [WP.spec_ok]
      rw [hit]
      exact ⟨ext, v, stop,
        { tr with marks := ⟨.module_export_name, "name", q.pos.val, stop⟩ :: tr.marks },
        rfl, rel, tokens⟩
    | Err e =>
      cases e
      case Miss =>
        rw [post.2, Initial.markReply, Initial.choiceReply]
        have mode : ctx.mode = specMode t.mode := by rw [ext.1, hm]
        apply WP.spec_mono (read_export_string_spec src t q ctx mode hc ext.2.1 h32)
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

theorem export_string_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    export_string src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Full.moduleExportString.read ctx q.pos.val
        (Initial.scan (specSource src) q.pos.val .normal ctx.mode)) ⦄ := by
  rw [export_string]
  simpa only [reader.Input.scan_plain] using
    read_export_string_spec ⟨src, none⟩ s q ctx hm hc h h32

theorem parse_module_export_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_module_export_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .module_export_name ctx q.pos.val) ⦄ := by
  rw [parse_module_export_name]
  simpa only [reader.Input.run_plain] using
    read_module_export_name_spec ⟨src, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.named
