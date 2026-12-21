import Spec.TypeScript.Full.Rules.Literal

namespace Spec.TypeScript.Full

open Initial (Form)

def referenceToken {Out r} : Form Out r Token :=
  .guard (fun ctx t => ctx.permitsReference t.kind) (.name .normal .ordinary)

def nameLeaf {Out r} (label : Alternative r) (token : Form Out r Token) : Form Out r Node :=
  .tag label (.mapWithContext (fun ctx t => Node.inContext ctx t.span .identifier (.derived .nil)) token)

def identifierReference {Out} : Form Out .identifier_reference Node :=
  nameLeaf ⟨"name", by decide⟩ referenceToken

def bindingIdentifier {Out} : Form Out .binding_identifier Node :=
  nameLeaf ⟨"name", by decide⟩ (.name .normal .ordinary)

def labelIdentifier {Out} : Form Out .label_identifier Node :=
  nameLeaf ⟨"name", by decide⟩ referenceToken

def propertyIdentifier {Out} : Form Out .property_identifier Node :=
  nameLeaf ⟨"name", by decide⟩ (.name .normal .property)

def privateLeaf : Leaf .private_name :=
  ⟨⟨"hash", by decide⟩, .privateIdentifier, .privateIdentifier, fun _ => .derived .nil⟩

def privateName {Out} : Form Out .private_name Node := privateLeaf.form .normal

end Spec.TypeScript.Full
