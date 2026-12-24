import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.Signature

namespace Spec.TypeScript.Full

open Initial (opt)

inductive NamedTail where
  | method (types : Option Delimited) (args : Delimited) (result : Option Node) (stop : Nat)
  | property (ty init : Option Node) (stop : Nat)

def NamedTail.build (ctx : Initial.Context) (name : Node) (question : Option Node) : NamedTail → Node
  | .method types args result stop =>
    Node.inContext ctx ⟨name.span.start, stop⟩ .methodSignature
      (.optionalMany none (.child name (.optional question (.optionalMany (types.map Delimited.items)
        (.many args.items (.optional result (.derived .nil)))))))
  | .property ty init stop =>
    Node.inContext ctx ⟨name.span.start, stop⟩ .propertySignature
      (.optionalMany none (.child name (.optional question (.optional ty (.optional init .nil)))))

def signatureName : Body .named_signature Node :=
  .tag ⟨"name", by decide⟩ (.ref .property_name)

def signatureQuestion : Body .named_signature Node :=
  .tag ⟨"optional", by decide⟩ (tokenNode .question .questionToken .nil)

def methodTail : Body .named_signature NamedTail :=
  .tag ⟨"method", by decide⟩ (.map (fun (_, types, args, result, stop) => .method types args result stop)
    (.seq signatureStart (.cut signatureTail)))

def propertyTail : Body .named_signature NamedTail :=
  .tag ⟨"property", by decide⟩ (.map (fun (ty, init, stop) => .property ty init stop)
    (.seq (opt (.ref .annotation)) (.seq (opt (.ref .initializer)) memberStop)))

def namedSignature : Body .named_signature Node :=
  .mapWithContext (fun ctx (name, question, tail) => tail.build ctx name question)
    (.seq signatureName (.seq (opt signatureQuestion) (.choice methodTail propertyTail)))

end Spec.TypeScript.Full
