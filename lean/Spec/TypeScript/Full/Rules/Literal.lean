import Spec.TypeScript.Full.Tree

namespace Spec.TypeScript.Full

open Initial (Form)

def terminal {Out r} (label : Alternative r) (goal : Goal) (token : TokenKind) (kind : Kind)
    (fields : Token → Fields Node kind.layout) : Form Out r Node :=
  .tag label (.mapWithContext (fun ctx t => Node.inContext ctx t.span kind (fields t))
    (.tok goal token))

def literal {Out} : Form Out .literal Node :=
  let ordinary : List (Form Out .literal Node) :=
    [terminal ⟨"null", by decide⟩ .normal .kwNull .nullKeyword (fun _ => .nil),
     terminal ⟨"true", by decide⟩ .normal .kwTrue .trueKeyword (fun _ => .nil),
     terminal ⟨"false", by decide⟩ .normal .kwFalse .falseKeyword (fun _ => .nil),
     terminal ⟨"number", by decide⟩ .normal .numericLiteral .numericLiteral
       (fun _ => .derived (.derived .nil)),
     terminal ⟨"bigint", by decide⟩ .normal .bigIntLiteral .bigIntLiteral
       (fun _ => .derived .nil),
     terminal ⟨"string", by decide⟩ .normal .stringLiteral .stringLiteral
       (fun t => .derived (.derived (.flag t.flags.braced .nil)))]
  ordinary.foldr Form.choice
    (terminal ⟨"regex", by decide⟩ .regex .regex .regularExpressionLiteral (fun _ => .derived .nil))

end Spec.TypeScript.Full
