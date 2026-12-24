import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

inductive TypePrefixOp where
  | keyof | unique | readonly

def TypePrefixOp.token : TypePrefixOp → TokenKind
  | .keyof => .kwKeyof
  | .unique => .kwUnique
  | .readonly => .kwReadonly

def TypePrefixOp.label : TypePrefixOp → Alternative .type_operator
  | .keyof => ⟨"keyof", by decide⟩
  | .unique => ⟨"unique", by decide⟩
  | .readonly => ⟨"readonly", by decide⟩

theorem TypePrefixOp.valid (op : TypePrefixOp) :
    op.token ∈ [TokenKind.kwKeyof, .kwUnique, .kwReadonly] := by
  cases op <;> decide

def TypePrefixOp.node (op : TypePrefixOp) (span : Span) (flags : Flags) (child : Node) : Node :=
  .mk span .typeOperator (.token op.token op.valid (.child child .nil)) flags

def typePrefixOp (k : TokenKind) : Option TypePrefixOp :=
  if k = .kwKeyof then some .keyof
  else if k = .kwUnique then some .unique
  else if k = .kwReadonly then some .readonly
  else none

end Spec.TypeScript.Full
