import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TemplateTypeExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 50 .template_literal_type (.root .tsx) 0

example : (match parse "`plain`" with
    | .fail .miss => true
    | _ => false) = true := by decide +kernel

example : (match parse "`${T}${U}`" with
    | .hit (.mk _ .templateLiteralType (.child head (.many spans .nil)) _) 10 tr =>
      head.span == ⟨0, 3⟩ && spans.span == ⟨3, 10⟩ && !spans.trailingComma &&
      spans.values.map Node.span == [⟨3, 7⟩, ⟨7, 10⟩] &&
      tr.marks.take 1 == [⟨.template_literal_type, "substituted", 0, 10⟩] &&
      tr.marks.filter (·.rule == .template_type_span) ==
        [⟨.template_type_span, "type", 3, 4⟩, ⟨.template_type_span, "middle", 4, 7⟩,
         ⟨.template_type_span, "type", 7, 8⟩, ⟨.template_type_span, "tail", 8, 10⟩]
    | _ => false) = true := by decide +kernel

example : (match Initial.run grammar (Initial.ascii " keyof T /*c*/ }z`") 50
    .template_type_span (.root .ts) 0 with
    | .hit n 18 tr =>
      n.kind == .templateLiteralTypeSpan && n.span == ⟨1, 18⟩ &&
      n.children.map Node.kind == [.typeOperator, .templateTail] &&
      n.children.map Node.span == [⟨1, 8⟩, ⟨15, 18⟩] &&
      tr.tokens.map Token.goal == [.normal, .normal, .templateContinuation] &&
      tr.marks.filter (·.rule == .template_type_span) ==
        [⟨.template_type_span, "type", 0, 8⟩, ⟨.template_type_span, "tail", 8, 18⟩]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.TemplateTypeExamples
