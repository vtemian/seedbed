import Spec.TypeScript.Full.Tree

namespace Spec.TypeScript.Full

open Initial (Form)

structure Leaf (r : Rule) where
  label : Alternative r
  token : TokenKind
  kind : Kind
  fields : Token → Fields Node kind.layout

def Leaf.form {Out r} (leaf : Leaf r) (goal : Goal) : Form Out r Node :=
  .tag leaf.label (.mapWithContext (fun ctx t => Node.inContext ctx t.span leaf.kind (leaf.fields t))
    (.tok goal leaf.token))

def leafChoices {Out r} (xs : List (Leaf r)) (fallback : Form Out r Node) : Form Out r Node :=
  xs.foldr (fun leaf rest => .choice (leaf.form .normal) rest) fallback

def ordinaryLiterals : List (Leaf .literal) :=
  [⟨⟨"null", by decide⟩, .kwNull, .nullKeyword, fun _ => .nil⟩,
   ⟨⟨"true", by decide⟩, .kwTrue, .trueKeyword, fun _ => .nil⟩,
   ⟨⟨"false", by decide⟩, .kwFalse, .falseKeyword, fun _ => .nil⟩,
   ⟨⟨"number", by decide⟩, .numericLiteral, .numericLiteral, fun _ => .derived (.derived .nil)⟩,
   ⟨⟨"bigint", by decide⟩, .bigIntLiteral, .bigIntLiteral, fun _ => .derived .nil⟩,
   ⟨⟨"string", by decide⟩, .stringLiteral, .stringLiteral,
     fun t => .derived (.derived (.flag t.flags.braced .nil))⟩]

def regexLeaf : Leaf .literal :=
  ⟨⟨"regex", by decide⟩, .regex, .regularExpressionLiteral, fun _ => .derived .nil⟩

def literal {Out} : Form Out .literal Node :=
  leafChoices ordinaryLiterals (regexLeaf.form .regex)

end Spec.TypeScript.Full
