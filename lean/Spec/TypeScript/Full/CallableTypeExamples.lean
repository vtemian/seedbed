import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.CallableTypeExamples

private def parsed (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 50 .type (.root .tsx) 0

example : (match parsed " abstract\nnew <T>(x:T) => T" with
    | .hit n 27 tr =>
      n.kind == .constructorType && n.span == ⟨1, 27⟩ &&
      n.children.map Node.kind == [.abstractKeyword, .typeParameter, .parameter, .typeReference] &&
      tr.marks.take 3 == [⟨.type, "constructor", 0, 27⟩, ⟨.constructor_type, "abstract", 0, 27⟩,
        ⟨.type_parameters, "list", 13, 17⟩] &&
      tr.marks.contains ⟨.parameter_list, "parameters", 17, 22⟩ &&
      tr.marks.contains ⟨.signature_return, "arrow", 22, 27⟩
    | _ => false) = true := by decide +kernel

example : (match parsed "new () => x is T", parsed "\\u0061bstract", parsed "\\u0061bstract new() => T" with
    | .hit n 16 tr, .hit name 13 _, .fail (.syntaxError 0) =>
      n.children.map Node.kind == [.typePredicate] && name.kind == .typeReference &&
      tr.marks.contains ⟨.constructor_type, "new", 0, 16⟩
    | _, _, _ => false) = true := by decide +kernel

example : (match parsed "new /* */ X", parsed "new (x: T) /* */ ;", parsed "new () => ;" with
    | .fail (.syntaxError 10), .fail (.syntaxError 17), .fail (.syntaxError 10) => true
    | _, _, _ => false) = true := by decide +kernel

example : (match parsed "(T)", parsed "(T)\n=> U", parsed "(T?) /* */ ;" with
    | .hit group 3 _, .hit fn 8 tr, .fail (.syntaxError 11) =>
      group.kind == .parenthesizedType && fn.kind == .functionType &&
      tr.tokens.map Token.kind == [.leftParen, .identifier, .rightParen, .arrow, .identifier] &&
      tr.marks.take 3 == [⟨.type, "function", 0, 8⟩, ⟨.function_type, "parenthesized", 0, 8⟩,
        ⟨.parameter_list, "parameters", 0, 3⟩]
    | _, _, _ => false) = true := by decide +kernel

example : (match parsed "<T,>(x:T)=> x is T" with
    | .hit n 18 tr =>
      n.children.map Node.kind == [.typeParameter, .parameter, .typePredicate] &&
      tr.marks.take 3 == [⟨.type, "function", 0, 18⟩, ⟨.function_type, "generic", 0, 18⟩,
        ⟨.type_parameters, "list", 0, 4⟩] &&
      tr.marks.contains ⟨.signature_return, "arrow", 9, 18⟩
    | _ => false) = true := by decide +kernel

example : (match parsed "([T?])", parsed "([x]) => T" with
    | .hit group 6 _, .hit fn 10 tr =>
      group.kind == .parenthesizedType && fn.kind == .functionType &&
      tr.marks.filter (fun m => m.rule == .array_binding_pattern) ==
        [⟨.array_binding_pattern, "brackets", 1, 4⟩]
    | _, _ => false) = true := by decide +kernel

example : (match parsed "A | /* */ () => T", parsed " &new()=>C", parsed "A | (()=>T)" with
    | .fail (.syntaxError 3), .fail (.syntaxError 2), .hit n 11 _ =>
      n.children.map Node.kind == [.typeReference, .parenthesizedType]
    | _, _, _ => false) = true := by decide +kernel

example : (match parsed "A | () => ;", parsed "A & /* */ n\\u0065w()=>C", parsed "| (x:T) => T & () => T" with
    | .fail (.syntaxError 10), .fail (.syntaxError 10), .fail (.syntaxError 14) => true
    | _, _, _ => false) = true := by decide +kernel

private def ahead (text : String) : Initial.Reply Unit :=
  let src := Initial.ascii text
  Initial.eval src (Initial.run grammar src 50) (.root .tsx) 0 functionTypeAhead

example : (match parsed "(readonly T)", parsed "(readonly T)=>U" with
    | .hit group 12 a, .hit fn 15 b =>
      group.kind == .parenthesizedType && fn.kind == .functionType &&
      a.marks.contains ⟨.type_operator, "readonly", 1, 11⟩ &&
      b.marks.filter (fun m => m.rule == .modifier) == [⟨.modifier, "readonly", 1, 9⟩]
    | _, _ => false) = true := by decide +kernel

example : (match ahead "(public ...x)=>U", parsed "new (public ...x)=>U" with
    | .fail .miss, .hit ctor 20 tr => ctor.kind == .constructorType &&
      tr.marks.contains ⟨.parameter, "modifiers", 5, 11⟩
    | _, _ => false) = true := by decide +kernel

example : (match ahead "(public x)", ahead "(public x:T)", parsed "(public x:T);" with
    | .fail .miss, .hit () 0 tr, .fail (.syntaxError 12) => tr == {}
    | _, _, _ => false) = true := by decide +kernel

example : (match ahead "(pu\\u0062lic x)=>T", parsed "(pu\\u0062lic x)=>T" with
    | .hit () 0 tr, .fail (.syntaxError 1) => tr == {}
    | _, _ => false) = true := by decide +kernel

private def arguments (text : String) : Initial.Reply Delimited :=
  let src := Initial.ascii text
  Initial.eval src (Initial.run grammar src 60) (.root .tsx) 1 (expressionArguments (r := .left_hand_side))

example : (match arguments "f<(T,U>(x)", arguments "f<(1,U>(x)" with
    | .fail (.syntaxError 6), .fail (.syntaxError 4) => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<new F()>(x)", arguments "f<new Foo>(x)" with
    | .fail .miss, .fail (.syntaxError 6) => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<<T>>(x)", arguments "f<() => >(x)" with
    | .fail (.syntaxError 5), .fail (.syntaxError 8) => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<(x,public 1)=>T>(x)", arguments "f<new (@d?:T=1)=>T>(x)" with
    | .fail (.syntaxError 12), .fail (.syntaxError 9) => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<new (const x)=>T>(x)", arguments "f<new (export: T)=>T>(x)" with
    | .fail (.syntaxError 7), .fail (.syntaxError 7) => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<new (public 1,y)=>T>(x)", arguments "f<new (public if)=>T>(x)" with
    | .fail .miss, .fail .miss => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.CallableTypeExamples
