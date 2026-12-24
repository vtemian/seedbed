import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.StatementExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .statement (.root .ts) 0

private def statements : Node → Option (Span × Bool × List Kind)
  | .mk _ .block (.many xs (.flag lines .nil)) _ => some (xs.span, lines, xs.values.map Node.kind)
  | _ => none

example : (match parse "{\n  }" with
    | .hit n 5 tr =>
      statements n == some (⟨1, 1⟩, true, []) &&
      tr.marks.contains ⟨.statement_list, "items", 1, 1⟩
    | _ => false) = true := by decide +kernel

example : (match parse "{;{} /*c*/ ;}" with
    | .hit n 13 tr =>
      statements n == some (⟨1, 12⟩, false, [.emptyStatement, .block, .emptyStatement]) &&
      tr.marks.contains ⟨.empty_statement, "semicolon", 4, 12⟩
    | _ => false) = true := by decide +kernel

example : (match parse "{type A=T\nx}" with
    | .hit n 12 tr =>
      statements n == some (⟨1, 11⟩, false, [.typeAliasDeclaration, .expressionStatement]) &&
      tr.marks.contains ⟨.automatic_semicolon, "line_break", 9, 9⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "close_brace", 11, 11⟩
    | _ => false) = true := by decide +kernel

example : (match parse "type(x)", parse "({})" with
    | .hit a 7 _, .hit b 4 _ => a.kind == .expressionStatement && b.kind == .expressionStatement &&
      a.children.map Node.kind == [.callExpression] && b.children.map Node.kind == [.parenthesizedExpression]
    | _, _ => false) = true := by decide +kernel

example : (match parse "{;", parse "{} = x",
    Initial.run grammar (Initial.ascii "label: x") 70 .expression_statement (.root .ts) 0 with
    | .fail (.syntaxError 2), .fail (.syntaxError 3), .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

private def listItem (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .statement_list_item (.root .ts) 0

example : (match listItem "private in x", listItem "private\nin x", listItem "private enum E{}" with
    | .fail .miss, .hit expr 12 tr, .hit decl 16 _ =>
      expr.kind == .expressionStatement && decl.kind == .enumDeclaration &&
      tr.tokens.map Token.kind == [.kwPrivate, .kwIn, .identifier]
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.StatementExamples
