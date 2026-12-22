import Spec.TypeScript.Full.Rules.TypePredicate

namespace Spec.TypeScript.Full

open Initial (opt tok)

def jsdocFunctionHead : Body .jsdoc_function_type Token :=
  .map Prod.snd (.seq (.look (.seq (tok .kwFunction) (tok .leftParen))) (typeKeyword .kwFunction))

def jsdocFunctionSignature : Body .jsdoc_function_type Node :=
  .tag ⟨"signature", by decide⟩ (.mapWithContext (fun ctx (t, params, result, stop) =>
    Node.inContext ctx ⟨t.span.start, stop⟩ .jSDocFunctionType
      (.many params.items (.optional result (.derived .nil))))
    (.seq jsdocFunctionHead (.cut (.seq (.ref .jsdoc_parameters)
      (.seq (opt (returnAfter .colon)) .here)))))

def jsdocFunctionReference : Body .jsdoc_function_type Node :=
  .tag ⟨"reference", by decide⟩ (.mapWithContext (fun ctx t =>
    let name := Node.inContext ctx t.span .identifier (.derived .nil)
    Node.reference ctx name none t.span.stop) (tok .kwFunction))

def jsdocFunctionType : Body .jsdoc_function_type Node :=
  .choice jsdocFunctionSignature jsdocFunctionReference

end Spec.TypeScript.Full
