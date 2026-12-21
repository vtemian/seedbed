import Proofs.TypeScript.Parser.Arrow
import Proofs.TypeScript.Parser.Assignment
import Proofs.TypeScript.Parser.Binary
import Proofs.TypeScript.Parser.Forward
import Proofs.TypeScript.Parser.JsxAttribute
import Proofs.TypeScript.Parser.JsxElement
import Proofs.TypeScript.Parser.LeftHandSide
import Proofs.TypeScript.Parser.Primary
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem expression_group (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max) :
    ExpressionGroup src depth := by
  have ih : SmallerExpressions src depth := by
    intro d he
    exact expression_group src d h32
  exact ⟨expression.expression_step src depth ih, expression.conditional_step src depth ih,
    expression.assignment_step src depth ih, expression.concise_step src depth ih,
    expression.arrow_step src depth h32 ih, binary.shift_step src depth h32 ih,
    binary.multiplicative_step src depth h32 ih, postfix.primary_step src depth h32 ih,
    postfix.left_step src depth h32 ih, jsx.attribute_step src depth h32 ih,
    jsx.element_step src depth h32 ih⟩
termination_by depth.val
decreasing_by scalar_tac

theorem expression.parse_expression_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    expression.parse_expression src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .expression (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).expression s pos h

theorem expression.parse_conditional_expression_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    expression.parse_conditional_expression src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .conditional_expression (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).conditional s pos h

theorem expression.parse_assignment_expression_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    expression.parse_assignment_expression src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .assignment_expression (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).assignment s pos h

theorem expression.parse_concise_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    expression.parse_concise_body src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .concise_body (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).concise s pos h

theorem expression.parse_arrow_function_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    expression.parse_arrow_function src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .arrow_function (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).arrow s pos h

theorem binary.parse_shift_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    binary.parse_shift src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .shift (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).shift s pos h

theorem binary.parse_multiplicative_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    binary.parse_multiplicative src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .multiplicative (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).multiplicative s pos h

theorem postfix.parse_primary_expression_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    postfix.parse_primary_expression src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .primary_expression (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).primary s pos h

theorem postfix.parse_left_hand_side_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    postfix.parse_left_hand_side src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .left_hand_side (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).left s pos h

theorem jsx.parse_jsx_attribute_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    jsx.parse_jsx_attribute src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .jsx_attribute (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).jsxAttribute s pos h

theorem jsx.parse_jsx_self_closing_element_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    jsx.parse_jsx_self_closing_element src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .jsx_self_closing_element (.root (specMode s.mode)) pos.val) ⦄ :=
  (expression_group src depth h32).jsxElement s pos h

end seedbed_typescript.parser
