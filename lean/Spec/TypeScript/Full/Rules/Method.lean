import Spec.TypeScript.Full.Rules.FunctionBody

namespace Spec.TypeScript.Full

open Initial (FunctionKind Items opt)

def methodModifiers (kind : FunctionKind) : Body .method_declaration (Option (Items Node)) :=
  .guard (fun ctx mods =>
    let isAsync := match ctx.flags.classMember with
      | some flags => flags.isAsync
      | none => mods.any fun ms => ms.values.any fun m => m.kind == .asyncKeyword
    isAsync == kind.isAsync) memberModifiers

def methodKey (kind : FunctionKind) : Body .method_declaration (Node × Option Node × Option Node) :=
  let name : Body .method_declaration Node :=
    if kind.isGenerator then .cut (.ref .property_name) else .ref .property_name
  .seq name (.seq (opt (tokenNode .question .questionToken .nil))
    (opt (.guard (fun ctx _ => ctx.flags.classMember.isNone) (tokenNode .bang .exclamationToken .nil))))

def methodStart (kind : FunctionKind) : Body .method_declaration Unit :=
  if kind.isGenerator then .map (fun _ => ()) .here
  else .map (fun _ => ()) signatureStart

def Node.method (ctx : Initial.Context) (start : Nat) (mods : Option (Items Node))
    (star : Option Node) (name : Node) (question bang : Option Node) (types : Option Delimited)
    (args : Delimited) (result body : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .methodDeclaration
    (.optionalMany mods (.optional star (.child name (.optional question (.optional bang
      (.optionalMany (types.map Delimited.items) (.many args.items (.optional result
        (.optional body (.derived .nil))))))))))

def methodPart (label : Alternative .method_declaration) (kind : FunctionKind) :
    Body .method_declaration Node :=
  .tag label (.mapWithContext (fun ctx (first, mods, star, (name, q, b), _, ts, args, ty, body, stop) =>
    Node.method ctx first.span.start mods star name q b ts args ty body stop)
    (.seq (.peek .normal) (.seq (methodModifiers kind) (.seq (functionStar kind)
      (.seq (methodKey kind) (.seq (methodStart kind) (.cut (signatureWithBody kind))))))))

def methodDeclaration : Body .method_declaration Node :=
  .choice (methodPart ⟨"ordinary", by decide⟩ .ordinary)
    (.choice (methodPart ⟨"generator", by decide⟩ .generator)
      (.choice (methodPart ⟨"async", by decide⟩ .asyncFunction)
        (methodPart ⟨"async_generator", by decide⟩ .asyncGenerator)))

end Spec.TypeScript.Full
