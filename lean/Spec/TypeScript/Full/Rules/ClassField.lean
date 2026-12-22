import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.Signature

namespace Spec.TypeScript.Full

open Initial (opt)

def fieldMarkers : Body .property_declaration (Option Node × Option Node) :=
  .suffix (fun _ question => question.isNone)
    (opt (tokenNode .question .questionToken .nil)) (.ref .definite_assignment)

def fieldIssue (ctx : Initial.Context) (name : Node) (ty init : Option Node) (next : Token) :
    Option Nat :=
  if ctx.flags.typeProbe then none
  else if next.kind == .leftParen then some next.span.start
  else if next.kind == .at && !next.precedingLineBreak then some next.span.start
  else if name.kind == .identifier && ty.isNone && init.isNone &&
      (Initial.termination .statement name.span.stop next).isNone then some name.span.start
  else none

def propertyDeclaration : Body .property_declaration Node :=
  let head : Body .property_declaration
      (Node × (Option Node × Option Node) × Option Node × Option Node × Token) :=
    .validate (fun ctx (name, _, ty, init, next) => fieldIssue ctx name ty init next)
      (.seq (.ref .property_name) (.seq fieldMarkers (.seq (opt (.ref .annotation))
        (.seq (opt (.within .fieldInitializer (.ref .initializer))) (.peek .normal)))))
  .tag ⟨"field", by decide⟩ (.mapWithContext (fun ctx ((name, (question, bang), ty, init, _), stop) =>
    Node.inContext ctx ⟨name.span.start, stop⟩ .propertyDeclaration
      (.optionalMany none (.child name (.optional question (.optional bang
        (.optional ty (.optional init .nil)))))))
    (.seq head (checkedStop (.ref .terminator))))

def autoAccessor : Body .auto_accessor Node :=
  .tag ⟨"accessor", by decide⟩ (.ref .property_declaration)

end Spec.TypeScript.Full
