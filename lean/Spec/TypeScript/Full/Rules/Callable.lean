import Spec.TypeScript.Full.Body

namespace Spec.TypeScript.Full

def Node.functionType (ctx : Initial.Context) (types : Option Delimited)
    (parameters : Delimited) (result : Node) : Node :=
  .inContext ctx ⟨(types.getD parameters).span.start, result.span.stop⟩ .functionType
    (.optionalMany (types.map Delimited.items) (.many parameters.items
      (.child result (.derived (.derived .nil)))))

def Node.constructorType (ctx : Initial.Context) (pos : Nat) (modifier : Option Token)
    (keyword : Token) (types : Option Delimited) (parameters : Delimited) (result : Node) : Node :=
  let mods := modifier.map fun t =>
    Initial.Items.mk ⟨pos, t.span.stop⟩ [Node.inContext ctx t.span .abstractKeyword .nil] false
  .inContext ctx ⟨(modifier.getD keyword).span.start, result.span.stop⟩ .constructorType
    (.optionalMany mods (.optionalMany (types.map Delimited.items)
      (.many parameters.items (.child result (.derived .nil)))))

end Spec.TypeScript.Full
