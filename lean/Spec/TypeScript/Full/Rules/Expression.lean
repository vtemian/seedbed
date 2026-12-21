import Spec.TypeScript.Full.Rules.Binary

namespace Spec.TypeScript.Full

open Initial (opt tok)

def conditionalExpression : Body .conditional_expression Node :=
  .mapWithContext (fun ctx (test, tail) =>
    match tail with
    | none => test
    | some (question, yes, colon, no) => Node.conditional ctx test question.span yes colon.span no)
    (.seq (.tag ⟨"binary", by decide⟩ (.ref .logical_or))
      (opt (.tag ⟨"ternary", by decide⟩
        (.seq (tok .question)
          (.seq (.cut (.within .conditionalTrue (.ref .assignment_expression)))
            (.seq (.cut (tok .colon)) (.cut (.ref .assignment_expression))))))))

def assignmentExpression : Body .assignment_expression Node :=
  .tag ⟨"conditional", by decide⟩ (.ref .conditional_expression)

def expression : Body .expression Node :=
  .within .expression (binaryLevel ⟨"assignment", by decide⟩ (.ref .assignment_expression)
    ⟨⟨"comma", by decide⟩, .comma⟩)

end Spec.TypeScript.Full
