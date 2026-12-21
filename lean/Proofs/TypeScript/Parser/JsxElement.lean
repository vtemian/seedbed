import Proofs.TypeScript.Parser.Bounds
import Proofs.TypeScript.Parser.CallHead
import Proofs.TypeScript.Parser.JsxElementEval
import Proofs.TypeScript.Parser.JsxStep
import Proofs.TypeScript.Parser.PropertyName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx

open Spec.TypeScript Spec.TypeScript.Initial

private theorem attributes_bounds {src : Source} {depth : Nat} {ctx : Context} {pos q : Nat}
    {v : Node} {tr : Derivation} (hp : pos ≤ src.length)
    (h : attributesReply src ctx depth pos = .hit v q tr) :
    pos ≤ q ∧ q ≤ src.length := by
  unfold attributesReply gatherReply bindReply at h
  split at h
  · contradiction
  next xs _ _ he =>
    cases h
    exact (gather_safe (run_safe grammar src depth .jsx_attribute ctx) _ pos hp xs _ _ he).bounds

private theorem element_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : JsxAttributeSpec src depth) :
    jsx_self_closing_element_body src s pos depth ⦃ r out => NodeBodyPost (specSource src) s r out
      (elementReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold jsx_self_closing_element_body elementReply
  apply Post.bind (Parser.parser_take_spec s src pos .JsxTag .Less h .jsx_self_closing_element call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left t l _ ht vt _ hleft ⟨hl, _, h1⟩
  have hstart := (tok_bounds hleft).1.le
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (atom.property_word_spec src t left.stop .JsxTag true vt h32
    .jsx_self_closing_element call)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro tag u key tr hu vu _ hkey ⟨_, htag⟩
  have h2 := (eval_safe (run_safe grammar (specSource src) depth.val) _
    (.root (specMode t.mode)) left.stop.val h1 key _ tr hkey).bounds
  simp [← hu]
  apply Post.bind (head.optional_arguments_spec src u tag.span.stop depth vu h32)
  · intro e v
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro ⟨stop, args⟩ v types _ hv vv a htypes hargs
  have h3 := opt_run_bounds h2.2 htypes
  simp [← hv]
  apply Post.bind (attributes_spec src v stop depth vv h32 h3.2 ih)
  · intro e w
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro attrs w props _ hw vw b hprops ⟨_, hattrs⟩
  have h4 := attributes_bounds h3.2 hprops
  simp [← hw]
  apply Post.bind (Parser.parser_take_spec w src attrs.span.stop .JsxTag .Slash vw
    .jsx_self_closing_element call)
  · intro e y
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro slash y _ _ hy vy c _ ⟨_, h5, _⟩
  simp [← hy]
  apply Post.bind (Parser.parser_take_spec y src slash.stop .JsxTag .Greater vy
    .jsx_self_closing_element call)
  · intro e z
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right z r _ _ vz d _ ⟨hr, h6, hhi⟩
  have hlo := hstart.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.le.trans h6.le))))
  simp only [hl, specSpan] at hlo
  have hchildren := b.trans (c.trans d)
  have hn := htag.grow (b := z.arena) (a.trans hchildren)
  have hh := hargs.grow (t := z) hchildren
  have hp := hattrs.grow (b := z.arena) (c.trans d)
  unfold Means at hn hp
  unfold OptionalItemsRel at hh
  simp [hl, hr]
  apply Parser.parser_node_body _ _ _ _ _ h32 vz
  simp [decodeNode, decodeKind, specSpan, hlo, hhi, hn, hh, hp]

theorem element_step (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : SmallerExpressions src depth) : JsxElementSpec src depth := by
  intro s pos h
  unfold parse_jsx_self_closing_element
  apply jsx_gate h .jsx_self_closing_element "tag" pos jsx_self_closing_element_body elementReply
    (fun d hd => element_body_spec src s pos d h h32 (ih d hd).jsxAttribute)
  · rintro rfl; rfl
  · intro n he; simp only [he, run_element]

end seedbed_typescript.parser.jsx
