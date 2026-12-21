import Proofs.TypeScript.Parser.BinaryForms
import Proofs.TypeScript.Parser.ExpressionStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

theorem operand_spec (src : Slice U8) (s : Parser) (pos depth : Usize) (l : Level)
    (h : s.log.Valid) (ih : ExpressionGroup src depth) :
    operand src s pos depth l ⦃ r out => NodePost (specSource src) s r out
      (l.operand (run grammar (specSource src) depth.val) (.root (specMode s.mode)) pos.val) ⦄ := by
  unfold operand
  cases l with
  | Shift => exact ih.multiplicative s pos h
  | Multiplicative => exact ih.left s pos h

theorem operand_bounds {l : Level} {src : Source} {depth pos q : Nat} {ctx : Context}
    {v : Node} {tr : Derivation} (hp : pos ≤ src.length)
    (h : l.operand (run grammar src depth) ctx pos = .hit v q tr) :
    pos ≤ q ∧ q ≤ src.length := by
  cases l with
  | Shift => exact (run_safe grammar src depth .multiplicative ctx pos hp v q tr h).bounds
  | Multiplicative => exact (run_safe grammar src depth .left_hand_side ctx pos hp v q tr h).bounds

end seedbed_typescript.parser.binary
