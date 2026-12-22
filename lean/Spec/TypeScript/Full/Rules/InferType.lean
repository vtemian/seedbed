import Spec.TypeScript.Full.Rules.ConditionalType

namespace Spec.TypeScript.Full

open Initial (opt tok)

def inferCandidate : Body .infer_type (Token × Node) :=
  .seq (typeKeyword .kwExtends) (.cut (conditionalOperand .conditionalBound))

def discardedConstraint : Body .infer_type (Token × Node × Token) :=
  let head : Body .infer_type Token := .guard (fun ctx t =>
    !ctx.flags.typeProbe && ctx.flags.allowConditionalType && t.precedingLineBreak) (tok .kwExtends)
  .seq head (.seq (.within .typeProbe (conditionalOperand .conditionalBound)) (tok .question))

def inferAttempt : Body .infer_type (Token × Node) :=
  .map Prod.snd (.seq (.negative discardedConstraint) inferCandidate)

def inferConstraint : Body .infer_type Node :=
  let finish : Body .infer_type Token :=
    .guard (fun ctx t => !ctx.flags.allowConditionalType || t.kind != .question) (.peek .normal)
  .tag ⟨"constraint", by decide⟩ (.map (fun ((_, bound), _) => bound) (.seq inferAttempt finish))

def missingInferName : Body .infer_type Node :=
  let probe : Body .infer_type Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  .map Prod.snd (.seq probe (.choice (.ref .private_name)
    (.mapWithContext (fun ctx p => Node.inContext ctx ⟨p, p⟩ .identifier (.derived .nil)) .here)))

def inferName : Body .infer_type Node :=
  let lead : Body .infer_type Token := .validate (fun ctx t =>
    if ctx.flags.typeProbe || t.kind == .eof ||
        (Initial.NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind)
      then none else some t.span.start) (.peek .normal)
  .map Prod.snd (.seq lead (.choice (.ref .identifier_reference) missingInferName))

def Node.infer (ctx : Initial.Context) (start : Nat) (name : Node) (bound : Option Node) (stop : Nat) : Node :=
  let param := Node.inContext ctx ⟨name.span.start, stop⟩ .typeParameter
    (.optionalMany none (.child name (.optional bound (.optional none (.optional none .nil)))))
  Node.inContext ctx ⟨start, stop⟩ .inferType (.child param .nil)

def inferType : Body .infer_type Node :=
  let head : Body .infer_type (Token × Node) :=
    .tag ⟨"parameter", by decide⟩ (.seq (typeKeyword .kwInfer) (.cut inferName))
  .mapWithContext (fun ctx ((t, name), bound, stop) =>
    Node.infer ctx t.span.start name bound stop)
    (.seq head (.seq (opt inferConstraint) .here))

end Spec.TypeScript.Full
