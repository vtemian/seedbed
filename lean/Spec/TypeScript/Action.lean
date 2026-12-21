import Spec.TypeScript.Eval
import Spec.TypeScript.Tree

namespace Spec.TypeScript.Initial

theorem eval_action {Out : Rule → Type} {r : Rule} {α : Type}
    (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (a : Alternative r) (build : α → Out r) (children : Form Out r α) :
    eval src call ctx pos (action a build children) =
      if enabled r a ctx then
        match eval src call ctx pos children with
        | .fail reason => .fail reason
        | .hit value next trace =>
          .hit (build value) next ⟨trace.tokens, ⟨r, a.val, pos, next⟩ :: trace.marks⟩
      else .fail .miss := by
  rw [action, eval, eval]
  split
  · cases eval src call ctx pos children <;> rfl
  · rfl

private def fileItems : Grammar.body Value .file :=
  action ⟨"elements", by decide⟩
    (fun (start, statements, stop) => Items.mk ⟨start, stop⟩ statements false)
    (.here ⋄ .many (.ref .statement) ⋄ .here)

example (call : Call Value) (h : call .statement (.root .ts) 0 = .fail .miss) :
    eval [] call (.root .ts) 0 fileItems =
      .hit (Items.mk ⟨0, 0⟩ [] false) 0 ⟨[], [⟨.file, "elements", 0, 0⟩]⟩ := by
  simp only [fileItems, eval_action, eval, gather, h]
  rfl

private def numberType : Grammar.body Value .type :=
  action ⟨"number", by decide⟩ (fun t : Token => Node.mk t.span .numberKeyword) (tok .kwNumber)

example (call : Call Value) :
    eval (ascii " number") call (.root .ts) 0 numberType =
      .hit (Node.mk ⟨1, 7⟩ .numberKeyword) 7
        ⟨[⟨.kwNumber, ⟨1, 7⟩, [⟨.space, ⟨0, 1⟩⟩], .normal, .plain⟩], [⟨.type, "number", 0, 7⟩]⟩ := by
  have hs : scan (ascii " number") 0 .normal .ts =
      .ok ⟨.kwNumber, ⟨1, 7⟩, [⟨.space, ⟨0, 1⟩⟩], .normal, .plain⟩ := by decide +kernel
  simp only [numberType, eval_action, tok, eval, hs]
  rfl

private def jsxPrimary : Grammar.body Value .primary_expression :=
  action ⟨"jsx", by decide⟩ id (.ref .jsx_self_closing_element)

example (call : Call Value) :
    eval (ascii "<A/>") call (.root .ts) 0 jsxPrimary = .fail .miss := by rfl

example (call : Call Value) (x : Node) (trace : Derivation)
    (h : call .jsx_self_closing_element (.root .tsx) 0 = .hit x 4 trace) :
    eval (ascii "<A/>") call (.root .tsx) 0 jsxPrimary =
      .hit x 4 ⟨trace.tokens, ⟨.primary_expression, "jsx", 0, 4⟩ :: trace.marks⟩ := by
  rw [jsxPrimary, eval_action, eval, h]
  rfl

example (call : Call Value) (reason : Failure)
    (h : call .jsx_self_closing_element (.root .tsx) 0 = .fail reason) :
    eval (ascii "<A") call (.root .tsx) 0 jsxPrimary = .fail reason := by
  rw [jsxPrimary, eval_action, eval, h]
  rfl

end Spec.TypeScript.Initial
