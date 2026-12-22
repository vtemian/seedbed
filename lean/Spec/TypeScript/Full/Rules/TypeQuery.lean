import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (opt tok)

def missingQueryName : Body .type_query Node :=
  let boundary : Body .type_query Token := .guard (fun _ t =>
    t.kind == .greater || t.kind == .comma || t.kind == .rightParen || t.kind == .rightBracket ||
    t.kind == .bar || t.kind == .ampersand || t.kind == .leftBracket ||
    t.kind == .dot || t.kind == .less) (.peek .typeDelimiter)
  .map Prod.fst (.seq (missingTypeAt boundary)
    (.seq (.many (.attempt (.ref .qualified_name))) (opt (tok .dot))))

def typeQueryHead : Body .type_query (Token × Node) :=
  .tag ⟨"name", by decide⟩ (.seq (typeKeyword .kwTypeof)
    (.map Prod.snd (.seq (.guard (fun _ t => t.kind != .kwImport) (.peek .normal))
      (.choice missingQueryName (requiredProperty (.ref .entity_name))))))

def typeQueryArguments : Body .type_query Delimited :=
  .tag ⟨"arguments", by decide⟩ (.map Prod.snd
    (.seq (.guard (fun _ t => !t.precedingLineBreak && t.kind == .less) (.peek .normal))
      (.ref .type_arguments)))

def typeQuery : Body .type_query Node :=
  .mapWithContext (fun ctx ((t, name), args, stop) =>
    Node.inContext ctx ⟨t.span.start, stop⟩ .typeQuery
      (.child name (.optionalMany (args.map Delimited.items) .nil)))
    (.seq typeQueryHead (.seq (opt typeQueryArguments) .here))

end Spec.TypeScript.Full
