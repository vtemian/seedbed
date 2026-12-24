import Spec.TypeScript.Full.Rules.FunctionBody
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Full

open Initial (ascii tok)

def quotedConstructor : Body .constructor_declaration Token :=
  .map (fun (_, name, _) => name)
    (.guard (fun _ (units, _, next) => units == ascii "constructor" && next.kind == .leftParen)
      (.seq .stringAhead (.seq (tok .stringLiteral) (.peek .normal))))

def constructorDeclarationPart (label : Alternative .constructor_declaration)
    (name : Body .constructor_declaration Token) : Body .constructor_declaration Node :=
  .tag label (.mapWithContext (fun ctx (t, types, args, ty, body, stop) =>
    Node.inContext ctx ⟨t.span.start, stop⟩ .«constructor»
      (.optionalMany none (.optionalMany (types.map Delimited.items)
        (.many args.items (.optional ty (.optional body (.derived .nil)))))))
    (.seq name (.cut (signatureWithBody .ordinary))))

def constructorDeclaration : Body .constructor_declaration Node :=
  .choice (constructorDeclarationPart ⟨"keyword", by decide⟩ (typeKeyword .kwConstructor))
    (constructorDeclarationPart ⟨"quoted", by decide⟩ quotedConstructor)

end Spec.TypeScript.Full
