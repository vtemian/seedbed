import Proofs.TypeScript.Parser.Suffix
import Proofs.TypeScript.Parser.PropertyName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

theorem property_spec (src : Slice U8) (s : Parser) (base : Parsed) (depth : Usize)
    (v : Node) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hb : NodeRel (specSource src) s base v) :
    property src s base ⦃ r out => SuffixPost (specSource src) false v s r out
      (propertyReply (specSource src) (.root (specMode s.mode)) depth.val base.span.stop.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold property propertyReply tok
  apply Post.bind (Parser.parser_take_spec s src base.span.stop .Normal .Dot h .left_hand_side call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro dot t _ _ ht vt ha _ ⟨_, hdot, hlen⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (atom.property_name_spec src t dot.stop .Normal vt h32 .left_hand_side call)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro key u n tr _ vu ha' he ⟨hspan, hname⟩
  have hp := (eval_safe (run_safe grammar (specSource src) depth.val)
    (Initial.propertyName (r := .left_hand_side) .normal) (.root (specMode t.mode)) dot.stop.val
    hlen n _ tr he).bounds
  have hlt := Nat.lt_of_lt_of_le hdot hp.1
  have hlo := hb.bounds.1.trans hlt.le
  have hbase := hb.2.grow (b := u.arena) (ha.trans ha')
  unfold Means at hbase hname
  simp
  apply suffix_node _ _ _ _ _ _ h32 vu
  · simpa only [hb.1, specSpan] using hlt
  · simp [decodeNode, decodeKind, hlo, hp.2, hbase, hname, hb.1, hspan, specSpan]

end seedbed_typescript.parser.postfix
