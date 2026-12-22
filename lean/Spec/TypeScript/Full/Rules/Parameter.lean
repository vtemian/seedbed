import Spec.TypeScript.Full.Body

namespace Spec.TypeScript.Full

open Initial (opt tok)

def annotation : Body .annotation Node :=
  .tag ⟨"colon", by decide⟩ (.map Prod.snd (.seq (tok .colon) (.cut (.ref .type))))

def Node.thisParameter (ctx : Initial.Context) (t : Token) (ty : Option Node) (stop : Nat) : Node :=
  let name := Node.inContext ctx t.span .identifier (.derived .nil)
  Node.inContext ctx ⟨t.span.start, stop⟩ .parameter
    (.optionalMany none (.optional none (.child name
      (.optional none (.optional ty (.optional none .nil))))))

def thisParameter : Body .this_parameter Node :=
  .tag ⟨"this", by decide⟩ (.mapWithContext (fun ctx (t, ty, stop) => Node.thisParameter ctx t ty stop)
    (.seq (tok .kwThis) (.seq (opt (.ref .annotation)) .here)))

end Spec.TypeScript.Full
