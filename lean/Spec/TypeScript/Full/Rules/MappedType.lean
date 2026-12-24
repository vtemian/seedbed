import Spec.TypeScript.Full.Rules.MappedParts

namespace Spec.TypeScript.Full

open Initial (Enclosed Items opt tok)

def mappedAhead : Body .mapped_type Unit :=
  let signed : Body .mapped_type Token :=
    .map Prod.snd (.seq (.choice (tok .plus) (tok .minus)) (tok .kwReadonly))
  let plain : Body .mapped_type Token := .map (fun (_, _, _, t) => t)
    (.seq (opt (tok .kwReadonly)) (.seq (tok .leftBracket) (.seq referenceToken (tok .kwIn))))
  .look (.seq (tok .leftBrace) (.choice signed plain))

def mappedOpen : Body .mapped_type Token :=
  .map Prod.snd (.seq mappedAhead (tok .leftBrace))

def mappedBinder : Body .mapped_type (Enclosed (Node × Option Node)) :=
  .delimited (requiredRight .leftBracket) (.seq (.ref .mapped_type_parameter) (opt (.ref .remap)))
    (typeClose .rightBracket (requiredRight .rightBracket))

def mappedBody : Body .mapped_type
    (Option Node × Enclosed (Node × Option Node) × Option Node × Option Node × Nat × Items Node) :=
  .seq (opt (.ref .readonly_modifier)) (.seq mappedBinder
    (.seq (opt (.ref .optional_modifier)) (.seq (opt (.ref .annotation))
      (.seq (checkedStop (.ref .terminator)) (.ref .type_member_list)))))

def Node.mapped (ctx : Initial.Context) (span : Span) (ro : Option Node) (param : Node)
    (name question ty : Option Node) (members : Items Node) : Node :=
  .inContext ctx span .mappedType
    (.optional ro (.child param (.optional name (.optional question (.optional ty (.many members .nil))))))

def mappedType : Body .mapped_type Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    let (ro, binder, question, ty, _, members) := e.value
    Node.mapped ctx e.span ro binder.value.1 binder.value.2 question ty members)
    (.delimited mappedOpen mappedBody (typeClose .rightBrace (requiredRight .rightBrace))))

end Spec.TypeScript.Full
