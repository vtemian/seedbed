import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.YieldExamples

private def ordinary := Initial.Context.root .ts
private def generator := ordinary.enter (.functionBody .generator)

private def parse (ctx : Initial.Context) (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .yield_expression ctx 0

private def check (ctx : Initial.Context) (text label : String) (stop : Nat)
    (star : Option Span) (operand : Option (Kind × Span)) : Bool :=
  match parse ctx text with
  | .hit (.mk s .yieldExpression (.optional op (.optional arg .nil)) flags) q tr =>
    q == stop && s == ⟨0, stop⟩ && flags.yieldContext == ctx.flags.yieldContext &&
    op.map (fun n => (n.kind, n.span)) == star.map (fun span => (Kind.asteriskToken, span)) &&
    arg.map (fun n => (n.kind, n.span)) == operand &&
    tr.marks.contains ⟨.yield_expression, label, 0, q⟩
  | _ => false

example : check generator "yield;" "bare" 5 none none := by decide +kernel
example : check generator "yield\nx" "bare" 5 none none := by decide +kernel
example : check generator "yield/*\n*/x" "bare" 5 none none := by decide +kernel
example : check generator "yield x=y" "value" 9 none
    (some (.binaryExpression, ⟨6, 9⟩)) := by decide +kernel
example : check ordinary "yield x,y" "value" 7 none
    (some (.identifier, ⟨6, 7⟩)) := by decide +kernel
example : check generator "yield*\nx" "delegate" 8 (some ⟨5, 6⟩)
    (some (.identifier, ⟨7, 8⟩)) := by decide +kernel
example : check generator "yield/*a*/* /*b*/x" "delegate" 18 (some ⟨10, 11⟩)
    (some (.identifier, ⟨17, 18⟩)) := by decide +kernel

private def failure (ctx : Initial.Context) (text : String) : Option Initial.Failure :=
  match parse ctx text with
  | .fail reason => some reason
  | .hit .. => none

example : failure ordinary "yield +x" = some .miss := by decide +kernel
example : failure ordinary "yield* x" = some .miss := by decide +kernel
example : failure generator "yield*;" = some (.syntaxError 6) := by decide +kernel

end Spec.TypeScript.Full.YieldExamples
