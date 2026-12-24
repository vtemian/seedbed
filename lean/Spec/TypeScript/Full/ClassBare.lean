import Spec.TypeScript.Full.Rules.ClassElement

namespace Spec.TypeScript.Full

def bareClassElement : Node → Bool
  | .mk _ .classStaticBlockDeclaration (.optionalMany none _) _
  | .mk _ .«constructor» (.optionalMany none _) _
  | .mk _ .methodDeclaration (.optionalMany none _) _
  | .mk _ .propertyDeclaration (.optionalMany none _) _
  | .mk _ .indexSignature (.optionalMany none _) _
  | .mk _ .getAccessor (.optionalMany none _) _
  | .mk _ .setAccessor (.optionalMany none _) _ => true
  | _ => false

end Spec.TypeScript.Full
