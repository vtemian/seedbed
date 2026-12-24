import Spec.TypeScript.Full.Rules.AccessorSignature
import Spec.TypeScript.Full.Rules.IndexSignature
import Spec.TypeScript.Full.Rules.NamedSignature

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def modifiedSpan (mods : Items Node) (span : Span) : Span :=
  ⟨(mods.values.head?.map (·.span.start)).getD span.start, span.stop⟩

def applyMemberModifiers (mods : Items Node) : Node → Node
  | .mk s .propertySignature (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .propertySignature (.optionalMany (some mods) fs) flags
  | .mk s .methodSignature (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .methodSignature (.optionalMany (some mods) fs) flags
  | .mk s .indexSignature (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .indexSignature (.optionalMany (some mods) fs) flags
  | .mk s .getAccessor (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .getAccessor (.optionalMany (some mods) fs) flags
  | .mk s .setAccessor (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .setAccessor (.optionalMany (some mods) fs) flags
  | n => n

def memberBody : Body .type_member Node :=
  .choice (.tag ⟨"accessor", by decide⟩ (.ref .accessor_signature))
    (.choice (.tag ⟨"index", by decide⟩ (.ref .index_signature))
      (.tag ⟨"named", by decide⟩ (.ref .named_signature)))

def typeMember : Body .type_member Node :=
  let modifiers : Body .type_member (Items Node) := .tag ⟨"modifiers", by decide⟩ (.ref .modifier_list)
  .choice (.tag ⟨"signature", by decide⟩ (.ref .call_signature))
    (.map (fun (mods, member) => match mods with
      | none => member
      | some ms => applyMemberModifiers ms member) (.seq (opt modifiers) memberBody))

def afterMemberName (t : Token) : Bool :=
  t.kind == .leftParen || t.kind == .less || t.kind == .question || t.kind == .colon ||
    t.kind == .comma || t.kind == .semicolon || (Initial.insertion .statement t).isSome

def memberStart : Body .type_member_list Unit :=
  let direct : Body .type_member_list Token := .guard (fun _ t =>
    t.kind == .leftParen || t.kind == .less || t.kind == .kwGet || t.kind == .kwSet) (.peek .normal)
  let other : Body .type_member_list Token := .map (fun (_, _, t) => t)
    (.guard (fun _ (mods, name, t) =>
      (name.isNone && t.kind == .leftBracket) ||
      ((!mods.isEmpty || name.isSome) && afterMemberName t))
      (.seq (.many modifierToken) (.seq (opt literalPropertyToken) (.peek .normal))))
  .look (.choice direct other)

def typeMemberStep : Body .type_member_list Node :=
  .map Prod.snd (.seq memberStart (.ref .type_member))

def typeMemberList : Body .type_member_list (Items Node) :=
  .tag ⟨"list", by decide⟩ (.map (fun (start, members, stop) => ⟨⟨start, stop⟩, members, false⟩)
    (.seq .here (.seq (.many typeMemberStep) .here)))

def typeLiteral : Body .type_literal Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .typeLiteral (.many e.value .nil))
    (.delimited (tok .leftBrace) (.ref .type_member_list)
      (typeClose .rightBrace (requiredRight .rightBrace))))

end Spec.TypeScript.Full
