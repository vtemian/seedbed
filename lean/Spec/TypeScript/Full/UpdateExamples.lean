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

example : (match parse "x!()!!" with
    | .hit n 6 tr => n.preorder.map Node.kind == [.nonNullExpression, .nonNullExpression,
        .callExpression, .nonNullExpression, .identifier] &&
      tr.marks.filter (fun m => m.label == "non_null") ==
        [⟨.left_hand_side, "non_null", 1, 2⟩, ⟨.left_hand_side, "non_null", 4, 5⟩,
         ⟨.left_hand_side, "non_null", 5, 6⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "new C /*a*/ !()!" with
    | .hit n 16 tr => n.preorder.map (fun x => (x.kind, x.span)) ==
        [(.nonNullExpression, ⟨0, 16⟩), (.newExpression, ⟨0, 15⟩),
         (.nonNullExpression, ⟨4, 13⟩), (.identifier, ⟨4, 5⟩)] &&
      tr.marks.contains ⟨.member_expression, "non_null", 5, 13⟩ &&
      tr.marks.contains ⟨.left_hand_side, "non_null", 15, 16⟩
    | _ => false) = true := by decide +kernel

private def separateBang (text : String) : Bool :=
  let src := Lexical.utf8_text text
  match parse text with
  | .hit n stop ⟨[_], _⟩ =>
    match (Initial.run grammar src 32 .unary_expression (.root .ts) stop : Initial.Reply Node) with
    | .hit (.mk s .prefixUnaryExpression (.token k _ (.child y .nil)) _) q ⟨[t, _], marks⟩ =>
      stop == 1 && n.kind == .identifier && q == src.length && s == ⟨q - 2, q⟩ &&
      k == .bang && t.precedingLineBreak && y.kind == .identifier &&
      marks.contains ⟨.unary_expression, "not", stop, q⟩
    | _ => false
  | _ => false

example : ["x\n!y", "x //hi\r\n!y", "x /*a\n*/ !y", "x/*\u2028*/!y"].all separateBang := by
  decide +kernel

end Spec.TypeScript.Full.UpdateExamples
