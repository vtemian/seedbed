import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeCloseRun
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

inductive CompoundForm where
  | tuple | literal
  deriving DecidableEq, Repr

def CompoundForm.rule : CompoundForm → Rule
  | .tuple => .tuple_type
  | .literal => .type_literal

def CompoundForm.label : (f : CompoundForm) → Alternative f.rule
  | .tuple => ⟨"brackets", by decide⟩
  | .literal => ⟨"braces", by decide⟩

def CompoundForm.opening : CompoundForm → TokenKind
  | .tuple => .leftBracket
  | .literal => .leftBrace

def CompoundForm.closing : CompoundForm → TokenKind
  | .tuple => .rightBracket
  | .literal => .rightBrace

def CompoundForm.build (f : CompoundForm) (ctx : Context) (span : Span) (items : Items Node) : Node :=
  match f with
  | .tuple => Node.inContext ctx span .tupleType (.many items .nil)
  | .literal => Node.inContext ctx span .typeLiteral (.many items .nil)

def compoundClose (f : CompoundForm) (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) (pos : Nat) : Reply Node :=
  bindReply (cutReply pos (typeCloseReply src ctx pos f.closing))
    (fun t q => .hit (f.build ctx ⟨start, t.span.stop⟩ items) q {})

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {items : Items Node} {f : CompoundForm}

theorem compoundClose_committed : compoundClose f src ctx start items pos ≠ .fail .miss := by
  unfold compoundClose
  cases typeCloseReply src ctx pos f.closing with
  | hit => simp [cutReply, bindReply]
  | fail why => cases why <;> simp [cutReply, bindReply]

theorem compoundClose_settled (owner : Rule) :
    compoundClose f src ctx start items pos ≠ .fail (.pending owner) := by
  unfold compoundClose
  cases h : typeCloseReply src ctx pos f.closing with
  | hit => simp [cutReply, bindReply]
  | fail why =>
    cases why <;> simp [cutReply, bindReply]
    exact fun eq => typeCloseReply_settled owner (eq ▸ h)

theorem eval_compoundClose :
    bindReply (cutReply pos (Doc.eval (owner := f.rule) src.entry src.bytes call ctx pos
      (typeClose f.closing (requiredRight f.closing))))
      (fun t q => .hit (f.build ctx ⟨start, t.span.stop⟩ items) q {}) =
      compoundClose f src ctx start items pos := by
  have ne : f.closing ≠ .eof := by cases f <;> decide
  rw [eval_typeCloseReply (src := src) ne]
  rfl

end Spec.TypeScript.Full
