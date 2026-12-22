import Spec.TypeScript.Scope

namespace Spec.TypeScript.Initial

private def outerGenerator := (Context.root .tsx).enter (.functionBody .asyncGenerator)

private def yieldAwait (ctx : Context) := (ctx.flags.yieldContext, ctx.flags.awaitContext)

example : outerGenerator.flags =
    { topLevel := false, yieldContext := true, awaitContext := true, allowReturn := true } := by
  decide +kernel

example : yieldAwait (outerGenerator.enter (.parameters .ordinary)) = (false, false) := by decide +kernel
example : yieldAwait (outerGenerator.enter (.parameters .generator)) = (true, false) := by decide +kernel
example : yieldAwait (outerGenerator.enter (.functionBody .asyncFunction)) = (false, true) := by
  decide +kernel
example : yieldAwait (outerGenerator.enter (.conciseArrow false)) = (false, false) := by decide +kernel
example : yieldAwait (outerGenerator.enter (.conciseArrow true)) = (false, true) := by decide +kernel

example : let head := (Context.root .tsx).enter (.declarationHead (some true) true)
    let params := (head.enter .exportBody).enter (.parameters .ordinary)
    head.flags.asyncModifier && head.flags.declarationExport == some true &&
    yieldAwait head == (false, false) && yieldAwait params == (false, false) &&
    yieldAwait (params.enter .parameterModifiers) == (false, true) &&
    params.flags.declarationExport.isNone && !params.flags.asyncModifier := by decide +kernel

example : let gen := (Context.root .ts).enter (.functionBody .generator)
    yieldAwait (gen.enter (.functionName .asyncFunction)) = (true, true) ∧
    yieldAwait (gen.enter (.parameters .asyncFunction)) = (false, true) := by decide +kernel

example : let params := (Context.root .ts).enter (.parameters .asyncFunction)
    yieldAwait (params.enter .parameterModifiers) = (false, false) ∧
    yieldAwait (params.enter .parameterBinding) = (false, true) ∧
    params.flags.topLevel = true ∧ (params.enter .parameterBinding).flags.topLevel = false := by
  decide +kernel

example : let params := outerGenerator.enter (.parameters .ordinary)
    yieldAwait (params.enter .parameterModifiers) = (false, true) ∧
    yieldAwait (params.enter .parameterBinding) = (false, false) := by decide +kernel

example : let outer := outerGenerator.enter (.parameters .ordinary)
    let inner := (outer.enter .parameterBinding).enter (.parameters .asyncGenerator)
    yieldAwait (inner.enter .parameterModifiers) = (true, false) ∧
    yieldAwait (inner.enter .parameterBinding) = (true, true) := by decide +kernel

example : let outer := outerGenerator.enter (.parameters .asyncGenerator)
    let index := outer.enter .indexParameters
    yieldAwait (outer.enter .parameterModifiers) = (true, true) ∧
    yieldAwait (index.enter .parameterModifiers) = (true, false) ∧
    yieldAwait (index.enter .parameterBinding) = (true, true) := by decide +kernel

private def initializer := outerGenerator.enter .disallowIn
private def decorated := initializer.enter .decorator

example : decorated.flags.decorator = true ∧ decorated.flags.allowIn = false := by decide +kernel
example : decorated.enter .expression = initializer := by decide +kernel
example : decorated.enter .conditionalTrue =
    { outerGenerator with flags := { outerGenerator.flags with allowArrowReturn := false } } := by
  decide +kernel
example : let mid := decorated.enter .conditionalTrue
    (mid.enter (.conciseArrow true)).flags.allowArrowReturn = false ∧
    (mid.enter (.conciseArrow false)).flags.allowArrowReturn = false ∧
    (mid.enter .expression).enter (.conciseArrow false) = outerGenerator.enter (.conciseArrow false) ∧
    mid.enter (.functionBody .ordinary) = outerGenerator.enter (.functionBody .ordinary) := by
  decide +kernel
example : initializer.enter .allowIn = outerGenerator := by decide +kernel
example : (decorated.enter (.functionBody .ordinary)).flags.decorator = false := by decide +kernel

private def bound := initializer.enter .conditionalBound
private def predicateType := initializer.enter .type

example : yieldAwait predicateType = (false, false) ∧ predicateType.flags.allowIn = false := by
  decide +kernel
example : bound.flags.allowConditionalType = false ∧ bound.enter .type = bound := by decide +kernel
example : bound.enter .conditionalArm = predicateType ∧ predicateType.flags.allowConditionalType = true := by
  decide +kernel

example : (Context.root .ts).enter (.classBody false) = (Context.root .ts).enter .strict := by
  decide +kernel
example : ((Context.root .ts).enter (.classBody true)).flags =
    { strict := true, awaitContext := true } := by decide +kernel

example : ((initializer.enter (.classBody false)).enter .fieldInitializer).flags.allowIn = true ∧
    yieldAwait ((initializer.enter (.classBody false)).enter .fieldInitializer) = (false, false) := by
  decide +kernel

example : let block := (outerGenerator.enter (.classBody false)).enter .staticBlock
    yieldAwait block = (false, true) ∧ block.flags.allowReturn = false ∧
    outerGenerator.flags.allowReturn = true := by decide +kernel

example : (Context.root .ts).enter .ambient = Context.forFile .dts false := by decide +kernel

end Spec.TypeScript.Initial
