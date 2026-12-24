import Proofs.TypeScript.Parser.Choice
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def NodeSpec (fn : Slice U8 → Parser → Usize → Usize → Computation Parsed)
    (target : Call Value → Context → Nat → Reply Node) (src : Slice U8) (depth : Usize) : Prop :=
  ∀ (s : Parser) (pos : Usize), s.log.Valid →
    fn src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (target (run grammar (specSource src) depth.val) (.root (specMode s.mode)) pos.val) ⦄

abbrev ExpressionSpec :=
  NodeSpec expression.parse_expression (fun call => call .expression)

abbrev ConditionalSpec :=
  NodeSpec expression.parse_conditional_expression (fun call => call .conditional_expression)

abbrev AssignmentSpec :=
  NodeSpec expression.parse_assignment_expression (fun call => call .assignment_expression)

abbrev ConciseSpec :=
  NodeSpec expression.parse_concise_body (fun call => call .concise_body)

abbrev ArrowSpec :=
  NodeSpec expression.parse_arrow_function (fun call => call .arrow_function)

abbrev ShiftSpec :=
  NodeSpec binary.parse_shift (fun call => call .shift)

abbrev MultiplicativeSpec :=
  NodeSpec binary.parse_multiplicative (fun call => call .multiplicative)

abbrev PrimarySpec :=
  NodeSpec postfix.parse_primary_expression (fun call => call .primary_expression)

abbrev LeftSpec :=
  NodeSpec postfix.parse_left_hand_side (fun call => call .left_hand_side)

abbrev JsxAttributeSpec :=
  NodeSpec jsx.parse_jsx_attribute (fun call => call .jsx_attribute)

abbrev JsxElementSpec :=
  NodeSpec jsx.parse_jsx_self_closing_element (fun call => call .jsx_self_closing_element)

structure ExpressionGroup (src : Slice U8) (depth : Usize) : Prop where
  expression : ExpressionSpec src depth
  conditional : ConditionalSpec src depth
  assignment : AssignmentSpec src depth
  concise : ConciseSpec src depth
  arrow : ArrowSpec src depth
  shift : ShiftSpec src depth
  multiplicative : MultiplicativeSpec src depth
  primary : PrimarySpec src depth
  left : LeftSpec src depth
  jsxAttribute : JsxAttributeSpec src depth
  jsxElement : JsxElementSpec src depth

abbrev SmallerExpressions (src : Slice U8) (depth : Usize) :=
  ∀ d : Usize, depth.val = d.val + 1 → ExpressionGroup src d

end seedbed_typescript.parser
