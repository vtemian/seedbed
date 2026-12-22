import Spec.TypeScript.Full.Rules.New

namespace Spec.TypeScript.Full

open Initial (Items)

variable (flags : Flags) (head : Node) (types : Items Node) (stop : Nat)

theorem Suffix.instantiation_node :
    Suffix.build flags none head ⟨.instantiation types, stop⟩ =
      .mk ⟨head.span.start, stop⟩ .expressionWithTypeArguments
        (.child head (.optionalMany (some types) .nil)) flags := rfl

theorem Node.callTarget_instantiation :
    Node.callTarget (Suffix.build flags none head ⟨.instantiation types, stop⟩) none =
      (head, some types) := rfl

theorem Node.callTarget_question (question : Node) :
    let target := Suffix.build flags none head ⟨.instantiation types, stop⟩
    Node.callTarget target (some question) = (target, none) := rfl

theorem Suffix.instantiation_eq_iff {a b : Node} {xs ys : Items Node} {p q : Nat} {f g : Flags} :
    Suffix.build f none a ⟨.instantiation xs, p⟩ = Suffix.build g none b ⟨.instantiation ys, q⟩ ↔
      a = b ∧ xs = ys ∧ p = q ∧ f = g := by
  constructor
  · intro h
    have parts : (a, some xs) = (b, some ys) := congrArg (fun n => Node.callTarget n none) h
    exact ⟨(Prod.mk.inj parts).1, Option.some.inj (Prod.mk.inj parts).2,
      congrArg (fun n => n.span.stop) h, congrArg Node.flags h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

variable (outer : Flags) (last : Nat)

theorem Suffix.call_instantiation (args : Items Node) :
    Suffix.build outer none (Suffix.build flags none head ⟨.instantiation types, stop⟩)
      ⟨.call args, last⟩ = .mk ⟨head.span.start, last⟩ .callExpression
        (.child head (.optional none (.optionalMany (some types) (.many args .nil)))) outer := rfl

theorem Suffix.tagged_instantiation (template : Node) :
    Suffix.build outer none (Suffix.build flags none head ⟨.instantiation types, stop⟩)
      ⟨.tagged template, last⟩ = .mk ⟨head.span.start, last⟩ .taggedTemplateExpression
        (.child head (.optional none (.optionalMany (some types) (.child template .nil)))) outer := rfl

theorem Suffix.call_question_instantiation (question : Node) (args : Items Node) :
    let target := Suffix.build flags none head ⟨.instantiation types, stop⟩
    Suffix.build outer (some question) target ⟨.call args, last⟩ =
      .mk ⟨head.span.start, last⟩ .callExpression
        (.child target (.optional (some question) (.optionalMany none (.many args .nil)))) outer := rfl

theorem Suffix.tagged_question_instantiation (question template : Node) :
    let target := Suffix.build flags none head ⟨.instantiation types, stop⟩
    Suffix.build outer (some question) target ⟨.tagged template, last⟩ =
      .mk ⟨head.span.start, last⟩ .taggedTemplateExpression
        (.child target (.optional (some question) (.optionalMany none (.child template .nil)))) outer := rfl

theorem Node.construct_instantiation (ctx : Initial.Context) (kw : Token) (args : Option Delimited) :
    Node.construct ctx kw (Suffix.build flags none head ⟨.instantiation types, stop⟩) args last =
      .inContext ctx ⟨kw.span.start, last⟩ .newExpression
        (.child head (.optionalMany (some types) (.optionalMany (args.map Delimited.items) .nil))) := rfl

end Spec.TypeScript.Full
