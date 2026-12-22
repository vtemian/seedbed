import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.Signature

namespace Spec.TypeScript.Full

open Initial (opt)

def fieldMarkers : Body .property_declaration (Option Node × Option Node) :=
  .suffix (fun _ question => question.isNone)
    (opt (tokenNode .question .questionToken .nil)) (.ref .definite_assignment)

def propertyDeclaration : Body .property_declaration Node :=
  .tag ⟨"field", by decide⟩ (.mapWithContext (fun ctx (name, (question, bang), ty, init, stop) =>
    Node.inContext ctx ⟨name.span.start, stop⟩ .propertyDeclaration
      (.optionalMany none (.child name (.optional question (.optional bang
        (.optional ty (.optional init .nil)))))))
    (.seq (.ref .property_name) (.seq fieldMarkers (.seq (opt (.ref .annotation))
      (.seq (opt (.within .fieldInitializer (.ref .initializer))) (checkedStop (.ref .terminator)))))))

def autoAccessor : Body .auto_accessor Node :=
  .tag ⟨"accessor", by decide⟩ (.ref .property_declaration)

end Spec.TypeScript.Full
