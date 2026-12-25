import Proofs.TypeScript.Parser.FullJsxWord
import Spec.TypeScript.Full.ReadJsxTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

theorem record_base_spec {s : full.Parser} {src : Source} {x : token.Token}
    {ctx : Initial.Context} {marks : List Initial.Mark}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (bounds : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length)
    (quiet : Initial.Derivation.observed ⟨[specToken x], marks⟩ =
      Full.HintReport.atom (specToken x) := by rfl) :
    record_base s (full.project ctx) x ⦃ r out => full.NodePost src s r out
      (.hit (Full.Node.jsxBase ctx (specToken x)) x.span.stop.val ⟨[specToken x], marks⟩) ⦄ := by
  simp only [record_base, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .KwThis = .kwThis by rfl, Full.Node.jsxBase, beq_iff_eq,
    show (specToken x).kind = specTokenKind x.kind by rfl]
  by_cases hx : specTokenKind x.kind = .kwThis
  · simp only [ite_eq_left hx, Std.bind_ok]
    refine primary.record_spec (x := x) h h32 ?_ rfl quiet
    rw [full.decodeNode, ite_eq_left bounds]; rfl
  · simp only [ite_eq_right hx, Std.bind_ok]
    refine primary.record_spec (x := x) h h32 ?_ rfl quiet
    rw [full.decodeNode, ite_eq_left bounds]; rfl

theorem tag_base_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    tag_base src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.jsxTagBaseReply ctx q.pos.val
        (Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .jsxTag)) ⦄ := by
  unfold tag_base
  rw [Full.jsxTagBaseReply, hm, hc]
  step with jsx_word.jsx_identifier_spec src s q.pos false as ⟨r, hr⟩
  cases r with
  | Err e =>
    obtain ⟨_, he, post⟩ := hr
    simp [he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, post⟩
  | Ok x =>
    simp only [jsx_word.WordPost] at hr
    have bounds := reader.scanned_bounds (src := specSource src.src) (x := x) (Full.jsxWordReply_hit hr).1
    rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    exact record_base_spec (ctx := ctx) (x := x) h h32 bounds

end seedbed_typescript.parser.jsx_member
