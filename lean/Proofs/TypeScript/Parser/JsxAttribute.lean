import Proofs.TypeScript.Parser.Bounds
import Proofs.TypeScript.Parser.JsxAttributeEval
import Proofs.TypeScript.Parser.JsxStep
import Proofs.TypeScript.Parser.NodeBody
import Proofs.TypeScript.Parser.PropertyName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx

open Spec.TypeScript Spec.TypeScript.Initial

private theorem attribute_body_spec (src : Slice U8) (h32 : U32.max < Usize.max) (s : Parser)
    (pos depth : Usize) (h : s.log.Valid) (ih : ExpressionSpec src depth) :
    jsx_attribute_body src s pos depth ⦃ r out => NodeBodyPost (specSource src) s r out
      (attributeReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold jsx_attribute_body attributeReply
  apply Post.bind (atom.property_name_spec src s pos .JsxTag h h32 .jsx_attribute call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro key t n _ ht vt _ _ hname
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (Parser.parser_take_spec t src key.span.stop .JsxTag .Equal vt .jsx_attribute call)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro equals u _ _ hu vu a _ ⟨_, he, _⟩
  simp [← hu]
  apply Post.bind (Parser.parser_take_spec u src equals.stop .JsxTag .LeftBrace vu .jsx_attribute call)
  · intro e v
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left v l _ hv vv b hleft ⟨hl, hlo, hhi⟩
  simp [← hv]
  apply Post.bind (ih v left.stop vv)
  · intro e w
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro value w x tr hw vw c hx ⟨_, hvalue⟩
  have hb := (run_safe grammar (specSource src) depth.val .expression (.root (specMode v.mode))
    left.stop.val hhi x _ tr hx).bounds
  simp [← hw]
  apply Post.bind (Parser.parser_take_spec w src value.span.stop .Normal .RightBrace vw
    .jsx_attribute call)
  · intro e y
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right y r _ _ vy d _ ⟨hr, hgt, hstop⟩
  have hmid := hb.1.trans hgt.le
  have hbrace := (tok_bounds hleft).1.le.trans hmid
  have hstart := hname.bounds.1.trans (he.le.trans (hlo.le.trans hmid))
  simp only [hl, specSpan] at hbrace
  have child := hvalue.grow (b := y.arena) d
  unfold Means at child
  simp [hname.1, hl, hr]
  apply Parser.parser_child (specSource src) _ _ _
    (.mk ⟨left.start.val, right.stop.val⟩ (.jsxExpression x)) h32 vy
  · simp [decodeNode, decodeKind, specSpan, hbrace, hstop, child]
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  intro id z _ vz hz hexpr
  have hn := hname.2.grow (b := z.arena) (a.trans (b.trans (c.trans (d.trans hz))))
  unfold Means at hn hexpr
  simp
  apply Parser.parser_node_body _ _ _ _ _ h32 vz
  simp [decodeNode, decodeKind, specSpan, hstart, hstop, hn, hexpr]

theorem attribute_step (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : SmallerExpressions src depth) : JsxAttributeSpec src depth := by
  intro s pos h
  unfold parse_jsx_attribute
  apply jsx_gate h .jsx_attribute "expression" pos jsx_attribute_body attributeReply
    (fun d hd => attribute_body_spec src h32 s pos d h (ih d hd).expression)
  · rintro rfl; rfl
  · intro n he; simp only [he, run_attribute]

end seedbed_typescript.parser.jsx
