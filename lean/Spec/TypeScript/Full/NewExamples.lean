import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.NewExamples

private def expr (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .expression (.root .ts) 0

private def simple (text : String) (present : Bool) : Bool :=
  match expr text with
  | .hit (.mk s .newExpression (.child c (.optionalMany none (.optionalMany args .nil))) _) q tr =>
    q == text.length && s == ⟨0, q⟩ && c.kind == .identifier && c.span == ⟨4, 5⟩ &&
    args.isSome == present && args.all (fun a => a.span == ⟨6, 6⟩ && a.values.isEmpty && !a.trailingComma) &&
    tr.marks.contains ⟨.primary_expression, "new", 0, q⟩ &&
    tr.marks.filter (fun m => m.rule == .new_expression) ==
      [⟨.new_expression, "constructor", 0, 5⟩] ++
        (if present then [⟨.new_expression, "arguments", 5, q⟩] else [])
  | _ => false

example : simple "new C" false := by decide +kernel
example : simple "new C()" true := by decide +kernel

example : (match expr "new f().x(y)[i]" with
    | .hit n 15 tr => n.preorder.map Node.kind == [.elementAccessExpression, .callExpression,
        .propertyAccessExpression, .newExpression, .identifier, .identifier, .identifier, .identifier] &&
      tr.marks.contains ⟨.primary_expression, "new", 0, 7⟩ &&
      tr.marks.contains ⟨.left_hand_side, "property", 7, 9⟩ &&
      tr.marks.contains ⟨.left_hand_side, "call", 9, 12⟩ &&
      tr.marks.contains ⟨.left_hand_side, "element", 12, 15⟩
    | _ => false) = true := by decide +kernel

example : (match expr "new Foo.bar [i] `x` (y)" with
    | .hit n 23 tr => n.kind == .newExpression &&
      tr.marks.filter (fun m => m.rule == .member_expression || m.rule == .new_expression) ==
        [⟨.new_expression, "constructor", 0, 19⟩, ⟨.member_expression, "primary", 3, 7⟩,
         ⟨.member_expression, "property", 7, 11⟩, ⟨.member_expression, "element", 11, 15⟩,
         ⟨.member_expression, "tagged", 15, 19⟩, ⟨.new_expression, "arguments", 19, 23⟩]
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match expr text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "new a?.b()" 5 := by decide +kernel
example : errorAt "new a /*x*/ ?.b()" 12 := by decide +kernel
example : errorAt "new import.meta" 4 := by decide +kernel

end Spec.TypeScript.Full.NewExamples
