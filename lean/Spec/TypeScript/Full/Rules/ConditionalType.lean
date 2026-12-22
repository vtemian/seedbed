import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (opt tok)

def conditionalExtends : Body .conditional_type Token :=
  .map (fun (_, _, t) => t)
    (.seq (.guard (fun ctx _ => ctx.flags.allowConditionalType) .context)
      (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) (typeKeyword .kwExtends)))

def conditionalSeparator (kind : TokenKind) : Body .conditional_type Unit :=
  let probe : Body .conditional_type Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  .choice (.map (fun _ => ()) (.seq probe (opt (tok kind))))
    (.map (fun _ => ()) (requiredRight kind))

def typeOperandEnd {r} : Body r Token :=
  .guard (fun _ t =>
    t.kind == .greater || t.kind == .comma || t.kind == .rightParen ||
    t.kind == .rightBracket || t.kind == .colon) (.peek .typeDelimiter)

def conditionalOperand {r} (scope : Initial.Scope) : Body r Node :=
  .choice (missingTypeAt typeOperandEnd) (.within scope (.ref .type))

def conditionalTail : Body .conditional_type (Node × Node × Node) :=
  .tag ⟨"extends", by decide⟩ (.map (fun (_, bound, _, yes, _, no) => (bound, yes, no))
    (.seq conditionalExtends (.cut
      (.seq (conditionalOperand .conditionalBound)
        (.seq (conditionalSeparator .question)
          (.seq (conditionalOperand .conditionalArm)
            (.seq (conditionalSeparator .colon) (conditionalOperand .conditionalArm))))))))

def conditionalType : Body .conditional_type Node :=
  .mapWithContext (fun ctx (head, tail) =>
    match tail with
    | none => head
    | some (bound, yes, no) => Node.inContext ctx ⟨head.span.start, no.span.stop⟩ .conditionalType
        (.child head (.child bound (.child yes (.child no .nil)))))
    (.seq (.tag ⟨"union", by decide⟩ (.ref .union_type)) (opt conditionalTail))

def typeRule : Body .type Node :=
  .within .type (.choice (.tag ⟨"function", by decide⟩ (.ref .function_type))
    (.choice (.tag ⟨"constructor", by decide⟩ (.ref .constructor_type))
      (.tag ⟨"conditional", by decide⟩ (.ref .conditional_type))))

end Spec.TypeScript.Full
