import Spec.TypeScript.Full.Rules.FunctionBody

namespace Spec.TypeScript.Full

open Initial (FunctionKind opt)

def declaredFunctionName : Body .function_declaration (Option Node) :=
  let check : Body .function_declaration Token := .validate (fun ctx t =>
    if ctx.flags.declarationExport == some true || Initial.NameRole.ordinary.accepts t.kind
      then none else some t.span.start) (.peek .normal)
  .map Prod.snd (.seq check (opt (.ref .binding_identifier)))

def declarationSignature (kind : FunctionKind) :
    Body .function_declaration (Delimited × Option Node × Option Node × Nat) :=
  let exported : Body .function_declaration Initial.Context :=
    .guard (fun ctx _ => ctx.flags.declarationExport.isSome) .context
  .choice (.map Prod.snd (.seq exported (.cut (.within .exportBody (functionSignature kind)))))
    (functionSignature kind)

def Node.declaredFunction (ctx : Initial.Context) (kw : Token) (star name : Option Node)
    (types : Option Delimited) (args : Delimited) (result body : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨kw.span.start, stop⟩ .functionDeclaration
    (.optionalMany none (.optional star (.optional name (.optionalMany (types.map Delimited.items)
      (.many args.items (.optional result (.optional body (.optionalMany none .nil))))))))

def functionDeclarationPart (label : Alternative .function_declaration) (kind : FunctionKind) :
    Body .function_declaration Node :=
  let keyword : Body .function_declaration Token :=
    .guard (fun ctx _ => ctx.flags.asyncModifier == kind.isAsync) (typeKeyword .kwFunction)
  .tag label (.mapWithContext (fun ctx (kw, star, name, types, args, result, body, stop) =>
    Node.declaredFunction ctx kw star name types args result body stop)
    (.seq keyword (.seq (functionStar kind) (.cut (.seq declaredFunctionName
      (.seq (opt (.ref .type_parameters)) (declarationSignature kind)))))))

def functionDeclaration : Body .function_declaration Node :=
  .choice (functionDeclarationPart ⟨"ordinary", by decide⟩ .ordinary)
    (.choice (functionDeclarationPart ⟨"generator", by decide⟩ .generator)
      (.choice (functionDeclarationPart ⟨"async", by decide⟩ .asyncFunction)
        (functionDeclarationPart ⟨"async_generator", by decide⟩ .asyncGenerator)))

end Spec.TypeScript.Full
