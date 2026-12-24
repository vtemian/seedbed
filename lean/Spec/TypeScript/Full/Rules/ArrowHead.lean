import Spec.TypeScript.Full.Rules.ArrowProbe
import Spec.TypeScript.Full.Rules.Parameter
import Spec.TypeScript.Full.Rules.TypePredicate

namespace Spec.TypeScript.Full

def asyncArrowHead : Body .async_arrow_head Node :=
  .tag ⟨"async", by decide⟩ (.mapWithContext (fun ctx (t, _) =>
    Node.inContext ctx t.span .asyncKeyword .nil)
    (.seq (typeKeyword .kwAsync) (.guard (fun _ next => !next.precedingLineBreak) (.peek .normal))))

def singleParameter : Body .single_parameter Node :=
  .tag ⟨"identifier", by decide⟩ (.mapWithContext (fun ctx name =>
    Node.parameter ctx none name none none none name.span.stop) (.ref .identifier_reference))

def parenthesizedHead : Body .parenthesized_head Delimited :=
  .tag ⟨"parameters", by decide⟩ (.ref .parameter_list)

def genericArrowHead : Body .generic_arrow_head Delimited :=
  .tag ⟨"parameters", by decide⟩ (.map Prod.snd
    (.seq (.guard (fun _ d => d != .declined) genericArrowDecision) (.ref .type_parameters)))

def returnAnnotation : Body .return_annotation Node :=
  .tag ⟨"colon", by decide⟩ (returnAfter .colon)

end Spec.TypeScript.Full
