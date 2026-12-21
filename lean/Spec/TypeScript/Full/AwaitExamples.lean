import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.AwaitExamples

private def ordinary := Initial.Context.root .ts
private def active := ordinary.enter (.functionBody .asyncFunction)

private def parse (ctx : Initial.Context) (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .expression ctx 0

private def walk (ctx : Initial.Context) (text : String) (stop : Nat) (kinds : List Kind) : Bool :=
  match parse ctx text with
  | .hit n q _ => q == stop && n.span == ⟨0, stop⟩ && n.preorder.map Node.kind == kinds &&
      n.preorder.all (fun child => child.flags.awaitContext == ctx.flags.awaitContext)
  | _ => false

example : [ordinary, active].all (fun ctx =>
    walk ctx "await x" 7 [.awaitExpression, .identifier] &&
    walk ctx "await #x" 8 [.awaitExpression, .privateIdentifier]) := by decide +kernel

example : walk ordinary "await +x" 8
    [.binaryExpression, .identifier, .plusToken, .identifier] := by decide +kernel
example : walk active "await +x" 8
    [.awaitExpression, .prefixUnaryExpression, .identifier] := by decide +kernel
example : walk ordinary "await /x/g" 10 [.binaryExpression, .binaryExpression, .identifier,
    .slashToken, .identifier, .slashToken, .identifier] := by decide +kernel
example : walk active "await /x/g" 10
    [.awaitExpression, .regularExpressionLiteral] := by decide +kernel
example : walk ordinary "await\nx" 5 [.identifier] := by decide +kernel
example : walk active "await\nx" 7 [.awaitExpression, .identifier] := by decide +kernel

private def failure : Initial.Reply Node → Option Initial.Failure
  | .fail reason => some reason
  | .hit .. => none

example : failure (parse active "await") = some (.syntaxError 5) := by decide +kernel
example : failure (parse ordinary "await in x") = some (.syntaxError 5) := by decide +kernel

private def direct (ctx : Initial.Context) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii "await(x)") 64 .await_expression ctx 0

example : failure (direct ordinary) = some .miss := by decide +kernel
example : (match direct active with
    | .hit n 8 _ => n.preorder.map Node.kind ==
        [.awaitExpression, .parenthesizedExpression, .identifier]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.AwaitExamples
