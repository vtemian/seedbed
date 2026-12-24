import Spec.TypeScript.Full.Rules.Declaration

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def classMemberScope (mods : Option (Items Node)) : Initial.Scope :=
  let has (kind : Kind) := mods.any fun ms => ms.values.any fun n => n.kind == kind
  .classMember {
    isAsync := has .asyncKeyword
    declared := has .declareKeyword
    accessor := has .accessorKeyword }

def classNamedModifiers (mods : Items Node) : Items Node :=
  if mods.values.any (fun n => n.kind == .declareKeyword) then
    { mods with values := mods.values.map ambientModifier }
  else mods

def applyClassModifiers (mods : Items Node) : Node → Node
  | .mk s .classStaticBlockDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .classStaticBlockDeclaration (.optionalMany (some mods) fs) flags
  | .mk s .«constructor» (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .«constructor» (.optionalMany (some mods) fs) flags
  | .mk s .methodDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .methodDeclaration
      (.optionalMany (some (classNamedModifiers mods)) fs) flags
  | .mk s .propertyDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .propertyDeclaration
      (.optionalMany (some (classNamedModifiers mods)) fs) flags
  | n => applyMemberModifiers mods n

def classElementBody : Body .class_element Node :=
  let select (isAccessor : Bool) : Body .class_element Initial.Context :=
    .guard (fun ctx _ => ctx.flags.classMember.any (·.accessor) == isAccessor) .context
  let choices : List (Body .class_element Node) := [
    .tag ⟨"static_block", by decide⟩ (.ref .static_block),
    .tag ⟨"getter", by decide⟩ (.ref .get_accessor),
    .tag ⟨"setter", by decide⟩ (.ref .set_accessor),
    .tag ⟨"constructor", by decide⟩ (.ref .constructor_declaration),
    .tag ⟨"index", by decide⟩ (.ref .index_signature),
    .tag ⟨"method", by decide⟩ (.within .classNamed (.ref .method_declaration)),
    .tag ⟨"accessor", by decide⟩
      (.map Prod.snd (.seq (select true) (.within .classNamed (.ref .auto_accessor))))]
  choices.foldr (fun a b => .choice a b) (.tag ⟨"property", by decide⟩
    (.map Prod.snd (.seq (select false) (.within .classNamed (.ref .property_declaration)))))

def classElement : Body .class_element Node :=
  let modifiers : Body .class_element (Items Node) :=
    .tag ⟨"modifiers", by decide⟩ (.within .classModifiers modifierGroups)
  .choice (.tag ⟨"empty", by decide⟩ (.ref .semicolon_element))
    (.map (fun (mods, member) => match mods with
      | none => member
      | some ms => applyClassModifiers ms member)
      (.scopedSeq classMemberScope (opt modifiers) classElementBody))

def classBody : Body .class_body Delimited :=
  let members : Body .class_body (Items Node) :=
    .map (fun (start, xs, stop) => ⟨⟨start, stop⟩, xs, false⟩)
      (.seq .here (.seq (.many (.ref .class_element)) .here))
  .tag ⟨"braces", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (tok .leftBrace) members (requiredRight .rightBrace)))

end Spec.TypeScript.Full
