import Spec.TypeScript.Full.Body
import Spec.TypeScript.Full.Rules.Literal

namespace Spec.TypeScript.Full

inductive TemplateTarget where
  | expression | type

def TemplateTarget.child {r} : TemplateTarget → Body r Node
  | .expression => .within .allowIn (.ref .expression)
  | .type => .ref .type

def Node.templateSpan (target : TemplateTarget) (ctx : Initial.Context) (value lit : Node) : Node :=
  let span := Span.mk value.span.start lit.span.stop
  match target with
  | .expression => .inContext ctx span .templateSpan (.child value (.child lit .nil))
  | .type => .inContext ctx span .templateLiteralTypeSpan (.child value (.child lit .nil))

def Node.isTemplateTail : Node → Bool
  | .mk _ .templateSpan (.child _ (.child lit .nil)) _ => lit.kind == .templateTail
  | .mk _ .templateLiteralTypeSpan (.child _ (.child lit .nil)) _ => lit.kind == .templateTail
  | _ => false

def templateFields : Fields Node Kind.templateHead.layout :=
  .derived (.derived (.derived (.derived .nil)))

def templateSpanForm {r : Rule} (target : TemplateTarget) (child middle tail : Alternative r)
    (goal : Goal) : Body r Node :=
  let m : Leaf r := ⟨middle, .templateMiddle, .templateMiddle, fun _ => templateFields⟩
  let t : Leaf r := ⟨tail, .templateTail, .templateTail, fun _ => templateFields⟩
  .mapWithContext (fun ctx (e, lit) => Node.templateSpan target ctx e lit)
    (.seq (.tag child target.child) (.cut (.choice (m.form goal) (t.form goal))))

def templateSpan : Body .template_span Node :=
  templateSpanForm .expression ⟨"expression", by decide⟩ ⟨"middle", by decide⟩ ⟨"tail", by decide⟩
    .templateContinuation

def Node.template (target : TemplateTarget) (ctx : Initial.Context)
    (head : Token) (spans : List Node) (stop : Nat) : Node :=
  let first := Node.inContext ctx head.span .templateHead templateFields
  let fields : Fields Node Kind.templateExpression.layout :=
    .child first (.many ⟨⟨head.span.stop, stop⟩, spans, false⟩ .nil)
  match target with
  | .expression => .inContext ctx ⟨head.span.start, stop⟩ .templateExpression fields
  | .type => .inContext ctx ⟨head.span.start, stop⟩ .templateLiteralType fields

def substitutedTemplate {r : Rule} (target : TemplateTarget) (label : Alternative r) (goal : Goal)
    (span : Body r Node) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (head, spans, stop) => Node.template target ctx head spans stop)
    (.seq (.tok goal .templateHead) (.seq (.through Node.isTemplateTail (.cut span)) .here)))

def templateForm {r : Rule} (lit head : Alternative r) (goal : Goal) (span : Body r Node) :
    Body r Node :=
  let plain : Leaf r :=
    ⟨lit, .noSubstitutionTemplateLiteral, .noSubstitutionTemplateLiteral, fun _ => templateFields⟩
  .choice (plain.form goal) (substitutedTemplate .expression head goal span)

def templateExpression : Body .template_expression Node :=
  templateForm ⟨"literal", by decide⟩ ⟨"substituted", by decide⟩ .templateStart (.ref .template_span)

def taggedTemplateSpan : Body .tagged_template_span Node :=
  templateSpanForm .expression ⟨"expression", by decide⟩ ⟨"middle", by decide⟩ ⟨"tail", by decide⟩
    .taggedTemplateContinuation

def taggedTemplate : Body .tagged_template Node :=
  templateForm ⟨"literal", by decide⟩ ⟨"substituted", by decide⟩ .normal (.ref .tagged_template_span)

def templateTypeSpan : Body .template_type_span Node :=
  templateSpanForm .type ⟨"type", by decide⟩ ⟨"middle", by decide⟩ ⟨"tail", by decide⟩ .templateContinuation

def templateLiteralType : Body .template_literal_type Node :=
  substitutedTemplate .type ⟨"substituted", by decide⟩ .templateStart (.ref .template_type_span)

end Spec.TypeScript.Full
