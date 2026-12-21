import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.UpdateExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Lexical.utf8_text text) 32 .update_expression (.root .ts) 0

private def before (text label : String) (op : TokenKind) (operand : Span) : Bool :=
  match parse text with
  | .hit (.mk s .prefixUnaryExpression (.token k _ (.child n .nil)) _) q ⟨[t, x], marks⟩ =>
    k == op && t.kind == op && n.span == operand && x.span == operand &&
    s == ⟨t.span.start, operand.stop⟩ && q == operand.stop &&
    marks.contains ⟨.update_expression, label, 0, q⟩
  | _ => false

private def after (text label : String) (op : TokenKind) : Bool :=
  match parse text with
  | .hit (.mk s .postfixUnaryExpression (.token k _ (.child n .nil)) _) q ⟨[x, t], marks⟩ =>
    k == op && t.kind == op && n.span == x.span && x.span == ⟨0, 1⟩ &&
    s == ⟨0, q⟩ && q == text.length && t.span == ⟨q - 2, q⟩ &&
    marks.contains ⟨.update_expression, label, 1, q⟩
  | _ => false

example : before " ++\nx" "pre_increment" .increment ⟨4, 5⟩ := by decide +kernel
example : before "\x2D\x2D1" "pre_decrement" .decrement ⟨2, 3⟩ := by decide +kernel
example : after "x/*ok*/++" "post_increment" .increment := by decide +kernel
example : after "x \x2D\x2D" "post_decrement" .decrement := by decide +kernel

example : ["\n", "\r", "\r\n", "/*\n*/", "\u2028", "\u2029"].all (fun sep =>
    match parse ("x" ++ sep ++ "++y") with
    | .hit n 1 ⟨[t], _⟩ => n.kind == .identifier && t.kind == .identifier
    | _ => false) := by decide +kernel

example : (match parse "++-x" with
    | .fail (.syntaxError 2) => true
    | _ => false) = true := by decide +kernel

example : (match (Initial.run grammar (Initial.ascii "++x**y++") 48 .expression (.root .tsx) 0 :
    Initial.Reply Node) with
    | .hit n 8 _ => n.preorder.map Node.kind ==
        [.binaryExpression, .prefixUnaryExpression, .identifier, .asteriskAsteriskToken,
         .postfixUnaryExpression, .identifier]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.UpdateExamples
