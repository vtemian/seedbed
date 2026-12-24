import Spec.TypeScript.Full.Rules.Modifier

namespace Spec.TypeScript.Full

def modifierKinds (xs : List Node) : Bool := xs.all fun n => n.kind != .metaProperty

end Spec.TypeScript.Full
