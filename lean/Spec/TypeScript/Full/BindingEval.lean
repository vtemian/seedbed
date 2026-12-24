import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

def Node.bindingParts : Node → Option (Option Node × Option Node × Node × Option Node)
  | .mk _ .bindingElement fields _ =>
    let .optional dots (.optional key (.child name (.optional init .nil))) := fields
    some (dots, key, name, init)
  | _ => none

variable {ctx : Initial.Context} {dots key init : Option Node} {name : Node}

theorem Node.bindingParts_binding :
    (binding ctx dots key name init).bindingParts = some (dots, key, name, init) := by rfl

theorem Node.bindingParts_elision (span : Span) (flags : Flags) :
    (Node.mk span .omittedExpression .nil flags).bindingParts = none := by rfl

theorem Node.binding_inj {dots' key' init' : Option Node} {name' : Node} :
    binding ctx dots key name init = binding ctx dots' key' name' init' ↔
      dots = dots' ∧ key = key' ∧ name = name' ∧ init = init' := by
  constructor
  · intro h
    simpa [bindingParts_binding] using congrArg Node.bindingParts h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem Node.binding_span :
    (binding ctx dots key name init).span =
      ⟨(dots.getD (key.getD name)).span.start, (init.getD name).span.stop⟩ := by rfl

theorem Node.binding_children :
    (binding ctx dots key name init).children =
      dots.toList ++ key.toList ++ (name :: init.toList) := by
  simp [binding, inContext, children, Fields.children]

open Initial

variable {src : Read.Input} {call : Call Value} {pos stop : Nat} {value : Node} {tr : Derivation}

theorem initializerTarget_strict (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos initializerTarget =
      choiceReply (call .assignment_expression ctx pos)
        (Doc.eval src.entry src.bytes call ctx pos (missingExpression (r := .initializer))) := by
  rw [initializerTarget, Doc.eval_choice, Doc.eval_choice, Doc.eval_ref]
  simp [missingInitializer, Doc.eval, strict, choiceReply]

theorem initializerTarget_hit (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos initializerTarget = .hit value stop tr ↔
      call .assignment_expression ctx pos = .hit value stop tr := by
  rw [initializerTarget_strict strict]
  cases call .assignment_expression ctx pos with
  | hit => rfl
  | fail why =>
    cases why <;> simp [choiceReply, missingExpression, Doc.eval_validate_hit]

theorem initializerTarget_probe (probe : ctx.flags.typeProbe = true) :
    Doc.eval src.entry src.bytes call ctx pos initializerTarget =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if t.kind ∈ [TokenKind.comma, .rightParen, .rightBracket, .rightBrace] then
          .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
        else choiceReply (call .assignment_expression ctx pos)
          (Doc.eval src.entry src.bytes call ctx pos (missingExpression (r := .initializer))) := by
  rw [initializerTarget, Doc.eval_choice, Doc.eval_choice, Doc.eval_ref]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [missingInitializer, Doc.eval, probe, hs, choiceReply]
  | ok t =>
    simp [missingInitializer, Doc.eval, probe, hs, Derivation.append, or_assoc]
    symm
    split <;> rfl

theorem completeParameterName_iff :
    completeParameterName ctx name = true ↔
      (ctx.flags.typeProbe = true → ∀ n ∈ name.preorder,
        n.kind = .identifier → n.span.start ≠ n.span.stop) := by
  cases h : ctx.flags.typeProbe <;> simp [completeParameterName, h]
  grind

end Spec.TypeScript.Full
