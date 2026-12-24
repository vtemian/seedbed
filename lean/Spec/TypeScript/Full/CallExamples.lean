import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.CallExamples

private def args (text : String) : Initial.Reply Delimited :=
  Initial.run grammar (Initial.ascii text) 48 .arguments (.root .ts) 1

private def check (text : String) (stop : Nat) (trailing : Bool) (kinds : List Kind) : Bool :=
  match args text with
  | .hit a q tr => a.span == ⟨1, q⟩ && q == text.length && a.items.span == ⟨2, stop⟩ &&
      a.items.trailingComma == trailing && a.items.values.map Node.kind == kinds &&
      tr.marks.contains ⟨.arguments, "parentheses", 1, q⟩
  | _ => false

example : check "f( /*x*/ )" 2 false [] := by decide +kernel
example : check "f(x, /*x*/ )" 4 true [.identifier] := by decide +kernel
example : check "f(...x,)" 7 true [.spreadElement] := by decide +kernel
example : (match args "f.x" with | .fail .miss => true | _ => false) = true := by decide +kernel

private def expr (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .expression (.root .ts) 0

example : (match expr "super()" with
    | .hit n 7 _ => n.preorder.map Node.kind == [.callExpression, .superKeyword]
    | _ => false) = true := by decide +kernel

example : (match expr "f(x)\n(y)" with
    | .hit n 8 tr =>
      n.preorder.map (fun x => (x.kind, x.span)) == [(.callExpression, ⟨0, 8⟩),
        (.callExpression, ⟨0, 4⟩), (.identifier, ⟨0, 1⟩), (.identifier, ⟨2, 3⟩), (.identifier, ⟨6, 7⟩)] &&
      tr.marks.filter (fun m => m.rule == .arguments || m.rule == .left_hand_side && m.label == "call") ==
        [⟨.left_hand_side, "call", 1, 4⟩, ⟨.arguments, "parentheses", 1, 4⟩,
         ⟨.left_hand_side, "call", 4, 8⟩, ⟨.arguments, "parentheses", 4, 8⟩]
    | _ => false) = true := by decide +kernel

private def restricted : Initial.Context := ⟨.tsx, { allowIn := false, decorator := true }⟩

example : (match (Initial.run grammar (Initial.ascii "f(x in y,...z in w)") 48 .left_hand_side
    restricted 0 : Initial.Reply Node) with
    | .hit n 19 tr => n.preorder.map (fun x => (x.flags.disallowIn, x.flags.decorator)) ==
        List.replicate 2 (true, true) ++ List.replicate 9 (false, false) &&
      tr.marks.contains ⟨.argument, "assignment", 2, 8⟩ && tr.marks.contains ⟨.argument, "spread", 9, 18⟩
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match expr text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "f(,x)" 2 := by decide +kernel
example : errorAt "f(x,,)" 4 := by decide +kernel
example : errorAt "f(...)" 5 := by decide +kernel
example : errorAt "f(x" 3 := by decide +kernel

private def walk (text : String) (kinds : List Kind) : Bool :=
  match expr text with
  | .hit n q _ => q == text.length && n.preorder.map Node.kind == kinds
  | _ => false

example : walk "super[k].f`a`(x).#p"
    [.propertyAccessExpression, .callExpression, .taggedTemplateExpression, .propertyAccessExpression,
     .elementAccessExpression, .superKeyword, .identifier, .identifier, .noSubstitutionTemplateLiteral,
     .identifier, .privateIdentifier] := by decide +kernel

example : walk "import('m',opts).default" [.propertyAccessExpression, .callExpression,
    .importKeyword, .stringLiteral, .identifier, .identifier] := by decide +kernel
example : walk "import.meta.url" [.propertyAccessExpression, .metaProperty, .identifier,
    .identifier] := by decide +kernel
example : walk "new.target[k]" [.elementAccessExpression, .metaProperty, .identifier,
    .identifier] := by decide +kernel

example : (match (Initial.run grammar (Initial.ascii "f.x[k]") 48 .left_hand_side
    restricted 0 : Initial.Reply Node) with
    | .hit n 3 _ => n.kind == .propertyAccessExpression && n.flags.decorator
    | _ => false) = true := by decide +kernel

example : (match (Initial.run grammar (Initial.ascii "a[k in xs,i]") 48 .left_hand_side
    ⟨.ts, { allowIn := false }⟩ 0 : Initial.Reply Node) with
    | .hit n 12 tr => n.preorder.map (fun x => x.flags.disallowIn) ==
        [true, true] ++ List.replicate 7 false &&
      tr.marks.contains ⟨.element_access, "brackets", 1, 12⟩
    | _ => false) = true := by decide +kernel

example : walk "a.\nx" [.propertyAccessExpression, .identifier, .identifier] := by decide +kernel
example : errorAt "a.\nx in y" 2 := by decide +kernel
example : errorAt "a[ ]" 2 := by decide +kernel
example : errorAt "a[1" 3 := by decide +kernel

end Spec.TypeScript.Full.CallExamples
