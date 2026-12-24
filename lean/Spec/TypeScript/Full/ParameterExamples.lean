import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ParameterExamples

private def receiver (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 30 .this_parameter
    ((Initial.Context.root .ts).enter (.parameters .asyncGenerator)) 0

example : (match receiver "thi\\u0073: T" with
    | .hit n 12 tr =>
      n.kind == .parameter && n.span == ⟨0, 12⟩ &&
      n.children.map Node.kind == [.identifier, .typeReference] &&
      n.children.map Node.flags == [n.flags, {}] && n.flags.awaitContext && n.flags.yieldContext &&
      tr.tokens.map Token.kind == [.kwThis, .colon, .identifier] &&
      tr.marks.take 2 == [⟨.this_parameter, "this", 0, 12⟩, ⟨.annotation, "colon", 9, 12⟩]
    | _ => false) = true := by decide +kernel

example : (match receiver "this?: T", receiver "this: )", receiver "this: thi\\u0073" with
    | .hit n 4 _, .fail (.syntaxError 6), .fail (.syntaxError 6) =>
      n.children.map Node.kind == [.identifier]
    | _, _, _ => false) = true := by decide +kernel

private def formal (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 40 .parameter (.root .tsx) 0

example : (match formal "...x?: T[] = a" with
    | .hit n 14 tr =>
      n.span == ⟨0, 14⟩ && n.children.map Node.kind ==
        [.dotDotDotToken, .identifier, .questionToken, .arrayType, .identifier] &&
      tr.marks.filter (fun m => m.rule == .parameter) ==
        [⟨.parameter, "binding", 0, 4⟩, ⟨.parameter, "optional", 4, 5⟩,
         ⟨.parameter, "annotation", 5, 10⟩, ⟨.parameter, "default", 10, 14⟩] &&
      tr.marks.contains ⟨.rest_parameter, "dots", 0, 3⟩
    | _ => false) = true := by decide +kernel

example : (match formal "this", formal "... this", formal "x = /* */ )" with
    | .hit _ 4 tr, .fail (.syntaxError 4), .fail (.syntaxError 10) =>
      tr.marks == [⟨.parameter, "this", 0, 4⟩, ⟨.this_parameter, "this", 0, 4⟩]
    | _, _, _ => false) = true := by decide +kernel

example : (match formal " /* */ @a export @d readonly static x?:T" with
    | .hit (.mk span .parameter (.optionalMany (some mods) _) _) 40 tr =>
      span == ⟨7, 40⟩ && mods.span == ⟨0, 35⟩ && !mods.trailingComma &&
      mods.values.map Node.kind == [.decorator, .exportKeyword, .decorator, .readonlyKeyword, .staticKeyword] &&
      tr.marks.filter (fun m => m.rule == .parameter) ==
        [⟨.parameter, "modifiers", 0, 35⟩, ⟨.parameter, "binding", 35, 37⟩,
         ⟨.parameter, "optional", 37, 38⟩, ⟨.parameter, "annotation", 38, 40⟩]
    | _ => false) = true := by decide +kernel

example : (match formal "static static x", formal "static export @d readonly static x" with
    | .hit first 13 _, .hit second 32 tr =>
      first.children.map Node.kind == [.staticKeyword, .identifier] &&
      second.children.map Node.kind ==
        [.staticKeyword, .exportKeyword, .decorator, .readonlyKeyword, .identifier] &&
      tr.marks.contains ⟨.parameter, "modifiers", 0, 25⟩ &&
      tr.marks.contains ⟨.binding_identifier, "name", 25, 32⟩
    | _, _ => false) = true := by decide +kernel

example : (match formal " /* */ public this:T", formal "@d this:)" with
    | .fail (.syntaxError 0), .fail (.syntaxError 8) => true
    | _, _ => false) = true := by decide +kernel

example : (match formal "@d /* */" with
    | .fail (.syntaxError 2) => true
    | _ => false) = true := by decide +kernel

private def probeFormal (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .parameter ((Initial.Context.root .tsx).enter .typeProbe) 0

example : (match probeFormal " /* */ public this:T" with
    | .hit n 20 tr =>
      n.span == ⟨7, 20⟩ && n.children.map Node.kind == [.publicKeyword, .identifier, .typeReference] &&
      tr.marks.contains ⟨.parameter, "this", 13, 20⟩
    | _ => false) = true := by decide +kernel

example : (match formal "x: /* */ =1", probeFormal "x: /* */ =1" with
    | .fail (.syntaxError 9), .hit n 11 tr =>
      n.span == ⟨0, 11⟩ && n.children.map Node.kind == [.identifier, .typeReference, .numericLiteral] &&
      n.children.map Node.span == [⟨0, 1⟩, ⟨2, 2⟩, ⟨10, 11⟩] &&
      tr.tokens.map Token.kind == [.identifier, .colon, .equal, .numericLiteral] &&
      tr.marks.contains ⟨.annotation, "colon", 1, 2⟩ &&
      tr.marks.contains ⟨.parameter, "default", 2, 11⟩
    | _, _ => false) = true := by decide +kernel

example : (match formal "this: )", probeFormal "this: )" with
    | .fail (.syntaxError 6), .hit n 5 tr =>
      n.span == ⟨0, 5⟩ && n.children.map Node.kind == [.identifier, .typeReference] &&
      n.children.map Node.span == [⟨0, 4⟩, ⟨5, 5⟩] &&
      tr.tokens.map Token.kind == [.kwThis, .colon] &&
      tr.marks.contains ⟨.annotation, "colon", 4, 5⟩
    | _, _ => false) = true := by decide +kernel

example : (match formal "x= /* */ )", probeFormal "x= /* */ )" with
    | .fail (.syntaxError 9), .hit n 2 tr =>
      n.span == ⟨0, 2⟩ && n.children.map Node.kind == [.identifier, .identifier] &&
      n.children.map Node.span == [⟨0, 1⟩, ⟨2, 2⟩] &&
      tr.tokens.map Token.kind == [.identifier, .equal] &&
      tr.marks.contains ⟨.initializer, "equal", 1, 2⟩ &&
      tr.marks.contains ⟨.parameter, "default", 1, 2⟩
    | _, _ => false) = true := by decide +kernel

example : (match formal "... ?:T", probeFormal "... ?:T" with
    | .fail (.syntaxError 4), .hit n 7 tr =>
      n.children.map Node.kind == [.dotDotDotToken, .identifier, .questionToken, .typeReference] &&
      n.children.map Node.span == [⟨0, 3⟩, ⟨3, 3⟩, ⟨4, 5⟩, ⟨6, 7⟩] &&
      tr.tokens.map Token.kind == [.ellipsis, .question, .colon, .identifier]
    | _, _ => false) = true := by decide +kernel

example : (match formal "... #p?", probeFormal "... #p?" with
    | .fail (.syntaxError 4), .hit n 7 tr =>
      n.children.map Node.span == [⟨0, 3⟩, ⟨4, 6⟩, ⟨6, 7⟩] &&
      tr.tokens.map Token.kind == [.ellipsis, .privateIdentifier, .question] &&
      tr.marks.contains ⟨.private_name, "hash", 3, 6⟩
    | _, _ => false) = true := by decide +kernel

private def arguments (text : String) : Initial.Reply Delimited :=
  let src := Initial.ascii text
  Initial.eval src (Initial.run grammar src 60) (.root .tsx) 1 (expressionArguments (r := .left_hand_side))

example : (match arguments "f<([x=])=>T>(x)", arguments "f<new ([x=])=>T>(x)" with
    | .fail .miss, .fail (.syntaxError 10) => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<new (#p)=>T>(x)", arguments "f<(#p)=>T>(x)" with
    | .fail (.syntaxError 7), .fail .miss => true
    | _, _ => false) = true := by decide +kernel

example : (match arguments "f<(x,?:T)=>T>(x)", arguments "f<(x,:T)=>T>(x)" with
    | .fail (.syntaxError 5), .fail .miss => true
    | _, _ => false) = true := by decide +kernel

private def formals (text : String) : Initial.Reply Delimited :=
  Initial.run grammar (Initial.ascii text) 40 .parameter_list
    ((Initial.Context.root .tsx).enter (.parameters .ordinary)) 0

example : (match formals " (this, ...x: T[], y?, /* */ )" with
    | .hit args 30 tr =>
      args.span == ⟨1, 30⟩ && args.items.span == ⟨2, 22⟩ && args.items.trailingComma &&
      args.items.values.map Node.span == [⟨2, 6⟩, ⟨8, 17⟩, ⟨19, 21⟩] &&
      tr.marks.take 1 == [⟨.parameter_list, "parameters", 0, 30⟩] &&
      tr.marks.filter (fun m => m.rule == .parameter) ==
        [⟨.parameter, "this", 2, 6⟩, ⟨.parameter, "binding", 7, 12⟩,
         ⟨.parameter, "annotation", 12, 17⟩, ⟨.parameter, "binding", 18, 20⟩,
         ⟨.parameter, "optional", 20, 21⟩]
    | _ => false) = true := by decide +kernel

example : (match formals "( /* */ )", formals "x", formals "(x, /* */ ,y)",
    formals "(x /* */ y)", formals "(x, /* */ " with
    | .hit args 9 tr, .fail .miss, .fail (.syntaxError 10), .fail (.syntaxError 9),
        .fail (.syntaxError 10) =>
      args.items.span == ⟨1, 1⟩ && args.items.values.isEmpty && !args.items.trailingComma &&
      tr.tokens.map Token.kind == [.leftParen, .rightParen]
    | _, _, _, _, _ => false) = true := by decide +kernel

private def probeFormals (text : String) : Initial.Reply Delimited :=
  Initial.run grammar (Initial.ascii text) 40 .parameter_list
    ((Initial.Context.root .tsx).enter .typeProbe) 0

example : (match formals "(x y => T", probeFormals "(x y => T" with
    | .fail (.syntaxError 3), .hit args 4 tr =>
      args.span == ⟨0, 4⟩ && args.items.span == ⟨1, 4⟩ &&
      args.items.values.map Node.span == [⟨1, 2⟩, ⟨3, 4⟩] &&
      tr.tokens.map Token.kind == [.leftParen, .identifier, .identifier]
    | _, _ => false) = true := by decide +kernel

example : (match probeFormals "(x,1)", probeFormals "(x,1,y)" with
    | .hit a 5 closed, .hit b 4 openList =>
      a.items.values.length == 1 && b.items.values.length == 1 &&
      !a.items.trailingComma && !b.items.trailingComma &&
      closed.tokens.map Token.kind == [.leftParen, .identifier, .comma, .numericLiteral, .rightParen] &&
      openList.tokens.map Token.kind == [.leftParen, .identifier, .comma, .numericLiteral]
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ParameterExamples
