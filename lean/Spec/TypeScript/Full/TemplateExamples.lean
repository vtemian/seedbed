import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TemplateExamples

private def parse (text : String) (ctx : Initial.Context := .root .ts) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .template_expression ctx 0

example : (match parse "`\\u{61}`" with
    | .hit n 8 ⟨[t], _⟩ =>
      n.kind == .noSubstitutionTemplateLiteral && t.goal == .templateStart && t.flags.braced
    | _ => false) = true := by decide +kernel

private def nested : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii "`${`${x}`}${y}`") 80 .expression (.root .tsx) 0

example : (match nested with
    | .hit (.mk _ .templateExpression (.child head (.many spans .nil)) _) 15 tr =>
      head.span == ⟨0, 3⟩ && spans.span == ⟨3, 15⟩ && !spans.trailingComma &&
      spans.values.map Node.span == [⟨3, 12⟩, ⟨12, 15⟩] &&
      tr.tokens.map Token.goal == [.templateStart, .templateStart, .normal, .templateContinuation,
        .templateContinuation, .normal, .templateContinuation] &&
      tr.marks.filter (·.rule == .template_span) ==
        [⟨.template_span, "expression", 3, 9⟩, ⟨.template_span, "expression", 6, 7⟩,
         ⟨.template_span, "tail", 7, 9⟩, ⟨.template_span, "middle", 9, 12⟩,
         ⟨.template_span, "expression", 12, 13⟩, ⟨.template_span, "tail", 13, 15⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "`${x in y}`" ⟨.ts, { allowIn := false, decorator := true }⟩ with
    | .hit n 11 _ => n.preorder.map (fun x => (x.flags.disallowIn, x.flags.decorator)) ==
        List.replicate 3 (true, true) ++ List.replicate 4 (false, false) ++ [(true, true)]
    | _ => false) = true := by decide +kernel

private def failure (text : String) : Option Initial.Failure :=
  match parse text with
  | .fail reason => some reason
  | _ => none

example : failure "`${}\\8`" = some (.syntaxError 3) := by decide +kernel
example : failure "`${x+}\\8`" = some (.syntaxError 5) := by decide +kernel
example : failure "`\\8${x+}`" = some (.lexical ⟨.nonOctalDecimalEscape, 1⟩) := by decide +kernel
example : failure "`\\8" = some (.lexical ⟨.unterminatedTemplate, 3⟩) := by decide +kernel
example : failure "`${x}\\8" = some (.lexical ⟨.nonOctalDecimalEscape, 5⟩) := by decide +kernel
example : failure "`${x" = some (.syntaxError 4) := by decide +kernel

private def expr (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .expression (.root .ts) 0

example : (match expr "f(x)`a``b`(y)" with
    | .hit n 13 tr => n.preorder.map Node.kind == [.callExpression, .taggedTemplateExpression,
        .taggedTemplateExpression, .callExpression, .identifier, .identifier,
        .noSubstitutionTemplateLiteral, .noSubstitutionTemplateLiteral, .identifier] &&
      tr.marks.filter (·.rule == .tagged_template) ==
        [⟨.tagged_template, "literal", 4, 7⟩, ⟨.tagged_template, "literal", 7, 10⟩]
    | _ => false) = true := by decide +kernel

private def invalid := "tag`\\8${x}\\9${y}\\8`"

private def preserved (t : Token) (expected : List Nat) : Bool :=
  let src := Initial.ascii invalid
  match templateLiteral src t.span.start (t.kind != .templateHead) true with
  | .ok (some lit) => lit.span == t.span && lit.flags.issue.isSome && lit.value src == expected
  | _ => false

example : (match expr invalid with
    | .hit n 19 ⟨[_, head, _, middle, _, tail], marks⟩ => n.kind == .taggedTemplateExpression &&
      [head, middle, tail].map Token.goal == [.normal, .taggedTemplateContinuation,
        .taggedTemplateContinuation] && preserved head [92, 56] && preserved middle [92, 57] &&
      preserved tail [92, 56] && marks.contains ⟨.left_hand_side, "tagged", 3, 19⟩
    | _ => false) = true := by decide +kernel

example : (match expr "`${tag`\\8`}`" with
    | .hit _ 12 tr => tr.tokens.map Token.goal == [.templateStart, .normal, .normal, .templateContinuation]
    | _ => false) = true := by decide +kernel

example : (match expr "tag`${`\\8`}`" with
    | .fail (.lexical ⟨.nonOctalDecimalEscape, 7⟩) => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.TemplateExamples
