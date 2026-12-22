import Spec.TypeScript.Full.Rules.AccessorSignature
import Spec.TypeScript.Full.Rules.FunctionBody

namespace Spec.TypeScript.Full

open Initial (Items opt)

def Node.valueAccessor (ctx : Initial.Context) (getter : Bool) (mods : Option (Items Node))
    (kw : Token) (name : Node) (types : Option Delimited) (args : Delimited)
    (ty body : Option Node) (stop : Nat) : Node :=
  let start := ((mods.bind (·.values.head?)).map (·.span.start)).getD kw.span.start
  let fields : Fields Node Kind.getAccessor.layout :=
    .optionalMany mods (.child name (.optionalMany (types.map Delimited.items)
      (.many args.items (.optional ty (.optional body (.derived .nil))))))
  if getter then .inContext ctx ⟨start, stop⟩ .getAccessor fields
  else .inContext ctx ⟨start, stop⟩ .setAccessor fields

def valueAccessor {r} (label : Alternative r) (getter : Bool) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (mods, kw, name, types, args, ty, body, stop) =>
    Node.valueAccessor ctx getter mods kw name types args ty body stop)
    (.seq (opt modifierGroups) (.seq (accessorLead getter)
      (.cut (.seq (.ref .property_name) (signatureWithBody .ordinary))))))

def getAccessor : Body .get_accessor Node :=
  valueAccessor ⟨"getter", by decide⟩ true

def setAccessor : Body .set_accessor Node :=
  valueAccessor ⟨"setter", by decide⟩ false

end Spec.TypeScript.Full
