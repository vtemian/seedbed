import Spec.TypeScript.Full.Rules.FunctionBody

namespace Spec.TypeScript.Full

open Initial (FunctionKind Items opt tok)

def functionExpressionStart (isAsync : Bool) : Body .function_expression (Nat × Option (Items Node)) :=
  if isAsync then
    let ahead : Body .function_expression Unit :=
      .look (.seq (tok .kwAsync) (.guard (fun _ t => !t.precedingLineBreak) (tok .kwFunction)))
    .mapWithContext (fun ctx (p, _, kw, _) =>
      let modifier := Node.inContext ctx kw.span .asyncKeyword .nil
      (kw.span.start, some ⟨⟨p, kw.span.stop⟩, [modifier], false⟩))
      (.seq .here (.seq ahead (.seq (typeKeyword .kwAsync) (typeKeyword .kwFunction))))
  else .map (fun t => (t.span.start, none)) (typeKeyword .kwFunction)

def functionExpressionTail (kind : FunctionKind) :
    Body .function_expression (Option Node × Option Delimited × Delimited × Option Node × Node) :=
  let name : Body .function_expression (Option Node) :=
    .within (.functionName kind) (opt (.ref .binding_identifier))
  let body : Body .function_expression Node := .map Prod.snd
    (.seq (signatureDelimiter .leftBrace) (.within (.functionBody kind) (.ref .function_body)))
  .seq name (.seq (opt (.ref .type_parameters))
    (.seq (functionParameters kind) (.seq (opt (returnAfter .colon)) body)))

def functionExpressionPart (label : Alternative .function_expression) (kind : FunctionKind) :
    Body .function_expression Node :=
  .tag label (.mapWithContext (fun ctx ((start, mods), star, name, types, args, ty, body) =>
    Node.inContext ctx ⟨start, body.span.stop⟩ .functionExpression
      (.optionalMany mods (.optional star (.optional name (.optionalMany (types.map Delimited.items)
        (.many args.items (.optional ty (.child body (.derived .nil)))))))))
    (.within .expression (.seq (functionExpressionStart kind.isAsync)
      (.seq (functionStar kind) (.cut (functionExpressionTail kind))))))

def functionExpression : Body .function_expression Node :=
  .choice (functionExpressionPart ⟨"ordinary", by decide⟩ .ordinary)
    (.choice (functionExpressionPart ⟨"generator", by decide⟩ .generator)
      (.choice (functionExpressionPart ⟨"async", by decide⟩ .asyncFunction)
        (functionExpressionPart ⟨"async_generator", by decide⟩ .asyncGenerator)))

end Spec.TypeScript.Full
