import Proofs.TypeScript.Parser.FullExportKeyword
import Proofs.TypeScript.Parser.FullExportNamespaceTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.export_namespace

open Spec.TypeScript

theorem read_namespace_export_declaration_spec (src : reader.Input) [src.Fresh] (s : full.Parser)
    (q : full.Request) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_namespace_export_declaration src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .namespace_export_declaration ctx q.pos.val) ⦄ := by
  unfold read_namespace_export_declaration
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_namespace_export_declaration, Full.Read.exportNamespaceReply]
    step with export_keyword_spec src s.mode q .KwExport false ctx hm hc as ⟨r, hk⟩
    cases r with
    | Err e =>
      obtain ⟨_, he, post⟩ := hk
      simp only [show specTokenKind .KwExport = .kwExport by rfl] at he
      simp [he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, post s⟩
    | Ok kw =>
      simp only [KeywordPost, show specTokenKind .KwExport = .kwExport by rfl] at hk
      have hlo := (reader.scanned_bounds (src := specSource src.src) (x := kw) (Full.Read.exportKeywordReply_hit hk).1).1
      simp only [hk, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        show (specToken kw).span.stop = kw.span.stop.val by rfl]
      step with export_keyword_spec src s.mode { q with pos := kw.span.stop }
        .KwAs false ctx hm hc as ⟨r, ha⟩
      cases r with
      | Err e =>
        obtain ⟨_, he, post⟩ := ha
        simp only [show specTokenKind .KwAs = .kwAs by rfl] at he
        simp [he, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, post s⟩
      | Ok marker =>
        simp only [KeywordPost, show specTokenKind .KwAs = .kwAs by rfl] at ha
        have mid := (Full.Read.scan_valid (Full.Read.exportKeywordReply_hit ha).1).1.1.bounds
        simp only [ha, Std.bind_ok, show (specToken marker).span.stop = marker.span.stop.val by rfl]
        step with export_keyword_spec src s.mode { q with pos := marker.span.stop }
          .KwNamespace true ctx hm hc as ⟨r, hn⟩
        cases r with
        | Err e =>
          obtain ⟨_, he, post⟩ := hn
          simp only [show specTokenKind .KwNamespace = .kwNamespace by rfl] at he
          simp [he, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, post s⟩
        | Ok ns =>
          simp only [KeywordPost, show specTokenKind .KwNamespace = .kwNamespace by rfl] at hn
          have last := (Full.Read.scan_valid (Full.Read.exportKeywordReply_hit hn).1).1.1.bounds
          simp only [hn, Std.bind_ok]
          step as ⟨i, hi⟩
          rw [show d = i.val by scalar_tac]
          step with push_head_spec s.log kw marker ns h as ⟨r, l, hl⟩
          rcases hl with ⟨rfl, hv, hp, large⟩ | ⟨rfl, hv, ht⟩
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            exact ⟨⟨rfl, hv, by simp, hp⟩, Or.inr large⟩
          simp only [Std.bind_ok, hc]
          refine export_namespace_tail_spec src s { s with log := l } i ctx q.pos.val kw marker ns
            hm ⟨rfl, hv, by simp, ?_⟩ h32 ⟨hlo.trans (mid.1.trans last.1), last.2⟩ ?_
          · change s.log.entries <+: l.entries
            rw [ht]
            exact List.prefix_append ..
          · simp [ht]

theorem parse_namespace_export_declaration_spec (src : Slice U8) (s : full.Parser)
    (q : full.Request) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_namespace_export_declaration src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .namespace_export_declaration ctx q.pos.val) ⦄ := by
  rw [parse_namespace_export_declaration]
  simpa only [reader.Input.run_plain] using
    read_namespace_export_declaration_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.export_namespace
