import Spec.TypeScript.Full.Rules.Signature
import Spec.TypeScript.Full.Rules.TypeParameter

namespace Spec.TypeScript.Full

open Initial (tok)

def expectedTypeKeyword {r} (kind : TokenKind) : Body r Token :=
  .map Prod.snd (.seq (signatureDelimiter kind) (typeKeyword kind))

def signedModifier {r} (label : Alternative r) (sign required : TokenKind)
    (kind : Kind) (fields : Fields Node kind.layout) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (t, _) => Node.inContext ctx t.span kind fields)
    (.seq (tok sign) (.cut (expectedTypeKeyword required))))

def readonlyModifier : Body .readonly_modifier Node :=
  .choice (.tag ⟨"readonly", by decide⟩ (.mapWithContext (fun ctx t =>
      Node.inContext ctx t.span .readonlyKeyword .nil) (typeKeyword .kwReadonly)))
    (.choice (signedModifier ⟨"plus", by decide⟩ .plus .kwReadonly .plusToken .nil)
      (signedModifier ⟨"minus", by decide⟩ .minus .kwReadonly .minusToken .nil))

def optionalModifier : Body .optional_modifier Node :=
  .choice (.tag ⟨"question", by decide⟩ (.mapWithContext (fun ctx t =>
      Node.inContext ctx t.span .questionToken .nil) (tok .question)))
    (.choice (signedModifier ⟨"plus", by decide⟩ .plus .question .plusToken .nil)
      (signedModifier ⟨"minus", by decide⟩ .minus .question .minusToken .nil))

def mappedTypeParameter : Body .mapped_type_parameter Node :=
  .tag ⟨"in", by decide⟩ (.mapWithContext (fun ctx (name, _, ty, stop) =>
    Node.typeParam ctx none name (some (.inl ty)) none stop)
    (.seq (.ref .property_identifier)
      (.cut (.seq (expectedTypeKeyword .kwIn) (.seq (.ref .type) .here)))))

def remap : Body .remap Node :=
  .tag ⟨"as", by decide⟩ (.map Prod.snd (.seq (typeKeyword .kwAs) (.cut (.ref .type))))

end Spec.TypeScript.Full
