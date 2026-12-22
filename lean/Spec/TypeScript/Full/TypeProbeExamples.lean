import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TypeProbeExamples

private def probe (text : String) (allowIn : Bool := true) : Initial.Reply Delimited :=
  Initial.run grammar (Initial.ascii text) 64 .type_arguments_in_expression ⟨.ts, { allowIn }⟩ 1

private def accepted (tail label : String) (allowIn : Bool := true) : Bool :=
  match probe ("a<T>" ++ tail) allowIn with
  | .hit args 4 tr =>
    args.span == ⟨1, 4⟩ && args.items.span == ⟨2, 3⟩ &&
    args.items.values.map Node.kind == [.typeReference] &&
    tr.tokens.map Token.kind == [.less, .identifier, .greater] &&
    tr.marks.filter (fun m => m.rule == .type_arguments_in_expression) ==
      [⟨.type_arguments_in_expression, "list", 1, 4⟩,
       ⟨.type_arguments_in_expression, label, 4, 4⟩]
  | _ => false

example : accepted "\n(x)" "call" := by decide +kernel
example : accepted "`x`" "template" := by decide +kernel
example : accepted "/*\n*/x" "line_break" := by decide +kernel
example : accepted "/x" "binary" := by decide +kernel
example : accepted " in xs" "binary" && accepted " in xs" "boundary" false := by decide +kernel
example : accepted "" "boundary" := by decide +kernel

private def declined (text : String) : Bool :=
  match probe text with
  | .fail .miss => true
  | _ => false

example : ["a<T>\n+x", "a<T>[x]", "a<if>(x)", "a<T"].all declined := by
  decide +kernel

private def startsInGenerator (text : String) : Bool :=
  let src := Initial.ascii text
  let ctx := (Initial.Context.root .tsx).enter (.functionBody .asyncGenerator)
  match Initial.eval src (Initial.run grammar src 1) ctx 0 typeArgumentStart with
  | .hit () 0 tr => tr == {}
  | _ => false

example : ["(await)", "((yield))", "(((const)))", "( - /*a*/ 1n)", "(-0x )", "((1__0))"].all
    startsInGenerator := by decide +kernel
example : ["await", "yield", "((if))", "(+1)", "((-x))"].all
    (fun s => !startsInGenerator s) := by decide +kernel

private def replay (text : String) (stop : Nat) (kinds : List TokenKind) : Bool :=
  declined text &&
    match (Initial.run grammar (Initial.ascii text) 64 .expression (.root .ts) 0 :
        Initial.Reply Node) with
    | .hit n q tr => n.kind == .binaryExpression && q == stop && tr.tokens.map Token.kind == kinds &&
      tr.tokens.all (fun t => t.goal == if t.kind == .regex then .regex else .normal) &&
      tr.marks.all (fun m => m.rule != .type_arguments_in_expression)
    | _ => false

example : replay "a<<b" 4 [.identifier, .leftShift, .identifier] := by decide +kernel
example : replay "a<T>>x" 6 [.identifier, .less, .identifier, .rightShift, .identifier] := by
  decide +kernel
example : replay "a<T>/=x/" 8 [.identifier, .less, .identifier, .greater, .regex] := by
  decide +kernel
example : replay "a<T>>=x" 3 [.identifier, .less, .identifier] &&
    (match Initial.scan (Initial.ascii "a<T>>=x") 3 .normal .ts with
    | .ok t => t.kind == .rightShiftAssign && t.span == ⟨3, 6⟩
    | _ => false) := by decide +kernel

end Spec.TypeScript.Full.TypeProbeExamples
