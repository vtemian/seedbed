import Spec.TypeScript.Full.Body
import Spec.TypeScript.Full.Rules.Literal

namespace Spec.TypeScript.Full

def Node.templateSpan (ctx : Initial.Context) (expr lit : Node) : Node :=
  .inContext ctx ⟨expr.span.start, lit.span.stop⟩ .templateSpan
    (.child expr (.child lit .nil))

def Node.isTemplateTail : Node → Bool
  | .mk _ .templateSpan (.child _ (.child lit .nil)) _ => lit.kind == .templateTail
  | _ => false

def templateFields : Fields Node Kind.templateHead.layout :=
  .derived (.derived (.derived (.derived .nil)))

def templateSpanForm {r : Rule} (expr middle tail : Alternative r) (goal : Goal) : Body r Node :=
  let m : Leaf r := ⟨middle, .templateMiddle, .templateMiddle, fun _ => templateFields⟩
  let t : Leaf r := ⟨tail, .templateTail, .templateTail, fun _ => templateFields⟩
  .mapWithContext (fun ctx (e, lit) => Node.templateSpan ctx e lit)
    (.seq (.tag expr (.within .allowIn (.ref .expression)))
      (.cut (.choice (m.form goal) (t.form goal))))

def templateSpan : Body .template_span Node :=
  templateSpanForm ⟨"expression", by decide⟩ ⟨"middle", by decide⟩ ⟨"tail", by decide⟩ .templateContinuation

def Node.template (ctx : Initial.Context) (head : Token) (spans : List Node) (stop : Nat) : Node :=
  let first := Node.inContext ctx head.span .templateHead templateFields
  .inContext ctx ⟨head.span.start, stop⟩ .templateExpression
    (.child first (.many ⟨⟨head.span.stop, stop⟩, spans, false⟩ .nil))

def substitutedTemplate {r : Rule} (label : Alternative r) (goal : Goal) (span : Body r Node) :
    Body r Node :=
  .tag label (.mapWithContext (fun ctx (head, spans, stop) => Node.template ctx head spans stop)
    (.seq (.tok goal .templateHead) (.seq (.through Node.isTemplateTail (.cut span)) .here)))

def templateForm {r : Rule} (lit head : Alternative r) (goal : Goal) (span : Body r Node) :
    Body r Node :=
  let plain : Leaf r :=
    ⟨lit, .noSubstitutionTemplateLiteral, .noSubstitutionTemplateLiteral, fun _ => templateFields⟩
  .choice (plain.form goal) (substitutedTemplate head goal span)

def templateExpression : Body .template_expression Node :=
  templateForm ⟨"literal", by decide⟩ ⟨"substituted", by decide⟩ .templateStart (.ref .template_span)

def taggedTemplateSpan : Body .tagged_template_span Node :=
  templateSpanForm ⟨"expression", by decide⟩ ⟨"middle", by decide⟩ ⟨"tail", by decide⟩
    .taggedTemplateContinuation

def taggedTemplate : Body .tagged_template Node :=
  templateForm ⟨"literal", by decide⟩ ⟨"substituted", by decide⟩ .normal (.ref .tagged_template_span)

end Spec.TypeScript.Full
