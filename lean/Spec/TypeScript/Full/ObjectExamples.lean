import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ObjectExamples

private def parse (ctx : Initial.Context) (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .object_literal ctx 0

private def sample : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii "{\n[a,b]?!:x,k?! =y,s,...r,}") 64 .expression (.root .ts) 0

example : (match sample with
    | .hit (.mk _ .objectLiteralExpression (.many xs (.flag true .nil)) _) 27 tr =>
      xs.span == ⟨1, 26⟩ && xs.trailingComma &&
      (xs.values.flatMap Node.preorder).map Node.kind ==
        [.propertyAssignment, .computedPropertyName, .binaryExpression, .identifier, .commaToken,
         .identifier, .questionToken, .exclamationToken, .identifier, .shorthandPropertyAssignment,
         .identifier, .questionToken, .exclamationToken, .equalsToken, .identifier,
         .shorthandPropertyAssignment, .identifier, .spreadAssignment, .identifier] &&
      tr.marks.contains ⟨.computed_name, "brackets", 1, 7⟩ &&
      (tr.marks.filter (·.rule == .property)).map (·.label) ==
        ["assignment", "default", "shorthand", "spread"]
    | _ => false) = true := by decide +kernel

example : (match parse (.root .tsx) "{get(){},get x(){},set x(v){},set}" with
    | .hit n stop tr =>
      stop == n.span.stop && n.children.map Node.kind == [.methodDeclaration, .getAccessor,
        .setAccessor, .shorthandPropertyAssignment] &&
      (tr.marks.filter (·.rule == .property)).map (·.label) ==
        ["method", "getter", "setter", "shorthand"]
    | _ => false) = true := by decide +kernel

example : (match parse (.root .ts) "{readonly x:1,public y,async z(){}}" with
    | .hit n _ _ => n.children.map (fun x => x.children.map Node.kind) ==
      [[.readonlyKeyword, .identifier, .numericLiteral], [.publicKeyword, .identifier],
       [.asyncKeyword, .identifier, .block]]
    | _ => false) = true := by decide +kernel

private def restricted : Initial.Context := ⟨.tsx, { allowIn := false, decorator := true }⟩

example : (match parse restricted "{[a in b]:x in y,k=v in w,...s}" with
    | .hit n 31 _ => n.preorder.map (fun x => (x.flags.disallowIn, x.flags.decorator)) ==
        List.replicate 3 (true, true) ++ List.replicate 4 (false, false) ++
        List.replicate 4 (false, true) ++ List.replicate 3 (true, true) ++
        List.replicate 4 (false, true) ++ List.replicate 2 (true, true)
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) (ctx : Initial.Context := restricted) : Bool :=
  match parse ctx text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "{...a in b}" 5 := by decide +kernel
example : errorAt "{@d m(){}}" 1 && errorAt "{x, @d y:1}" 4 := by decide +kernel
example : errorAt "{[]:0}" 2 := by decide +kernel
example : errorAt "{[a,b]}" 6 := by decide +kernel
example : errorAt "{a=}" 3 && errorAt "{a:}" 3 := by decide +kernel
example : errorAt "{await}" 6 (restricted.enter (.functionBody .asyncFunction)) := by decide +kernel
example : errorAt "{yield=1}" 6 (restricted.enter (.functionBody .generator)) := by decide +kernel
example : (match parse (restricted.enter (.functionBody .asyncFunction)) "{await:x,yield=1}" with
    | .hit n 17 _ => n.children.map Node.kind == [.propertyAssignment, .shorthandPropertyAssignment]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ObjectExamples
