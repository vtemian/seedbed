import Spec.TypeScript.Full.Rules.TypeAtoms
import Spec.TypeScript.Full.Rules.Yield

namespace Spec.TypeScript.Full

open Initial (opt tok)

def parameterConstraint : Body .type_parameter Node :=
  .tag ⟨"constrained", by decide⟩ (.map (fun (_, _, n) => n)
    (.seq (typeKeyword .kwExtends)
      (.cut (.seq (.choice typeAhead (.negative expressionStart)) (.ref .type)))))

def constraintExpression : Body .type_parameter Node :=
  .map (fun parts => parts.2.1) (.validate powerIssue (.seq (.peek .normal)
    (.seq (.choice (.ref .unary_expression) missingExpression) (.peek .normal))))

def expressionConstraint : Body .type_parameter Node :=
  .tag ⟨"expression", by decide⟩ (.map (fun (_, _, _, n) => n)
    (.seq (typeKeyword .kwExtends)
      (.seq (.negative typeAhead) (.seq expressionStart (.cut constraintExpression)))))

def typeBound : Body .type_parameter (Sum Node Node) :=
  .choice (.map Sum.inr expressionConstraint) (.map Sum.inl parameterConstraint)

def parameterDefault : Body .type_parameter Node :=
  .tag ⟨"default", by decide⟩ (.map Prod.snd
    (.seq (tok .equal) (.cut (.ref .type))))

def Node.typeParam (ctx : Initial.Context) (name : Node) (bound : Option (Sum Node Node))
    (fallback : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨name.span.start, stop⟩ .typeParameter
    (.optionalMany none (.child name (.optional (bound.bind Sum.getLeft?)
      (.optional fallback (.optional (bound.bind Sum.getRight?) .nil)))))

def typeParameter : Body .type_parameter Node :=
  .mapWithContext (fun ctx (name, bound, fallback, stop) => Node.typeParam ctx name bound fallback stop)
    (.seq (.tag ⟨"plain", by decide⟩ (.ref .identifier_reference))
      (.seq (opt typeBound) (.seq (opt parameterDefault) .here)))

def typeParameters : Body .type_parameters Delimited :=
  .tag ⟨"list", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (tok .less) (.commaItems (.ref .type_parameter) true true) typeArgumentClose))

end Spec.TypeScript.Full
