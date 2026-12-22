import Spec.TypeScript.Context

namespace Spec.TypeScript.Initial

inductive FunctionKind where
  | ordinary | generator | asyncFunction | asyncGenerator
  deriving DecidableEq, Repr

def FunctionKind.isAsync (kind : FunctionKind) : Bool :=
  kind == .asyncFunction || kind == .asyncGenerator

def FunctionKind.isGenerator (kind : FunctionKind) : Bool :=
  kind == .generator || kind == .asyncGenerator

inductive Scope where
  | declarationHead (exported : Option Bool) (isAsync : Bool)
  | functionName (kind : FunctionKind)
  | parameters (kind : FunctionKind)
  | indexParameters | parameterModifiers | parameterBinding | typeParameterModifiers
  | functionBody (kind : FunctionKind)
  | conciseArrow (isAsync : Bool)
  | classBody (exported : Bool)
  | classModifiers | classMember (mods : ClassMemberFlags) | classNamed | objectMember
  | fieldInitializer | staticBlock
  | jsx (entry : JsxEntry)
  | type | conditionalBound | conditionalArm | signatureReturn | typeProbe | jsdoc
  | disallowIn | allowIn | expression | freshAssignment | decorator | conditionalTrue
  | strict | ambient | withStatement | exportBody
  deriving DecidableEq, Repr

private def ContextFlags.signature (flags : ContextFlags) (kind : FunctionKind) : ContextFlags :=
  { flags with yieldContext := kind.isGenerator, awaitContext := kind.isAsync
               declarationExport := none, asyncModifier := false }

def ContextFlags.enter (f : ContextFlags) : Scope → ContextFlags
  | .declarationHead exported isAsync => { f with declarationExport := exported, asyncModifier := isAsync }
  | .functionName kind =>
    { f with yieldContext := f.yieldContext || kind.isGenerator
             awaitContext := f.awaitContext || kind.isAsync }
  | .parameters kind =>
    { f.signature kind with parameterOuterAwait := f.awaitContext, allowArrowReturn := true }
  | .indexParameters => { f with parameterOuterAwait := false }
  | .parameterModifiers => { f with awaitContext := f.parameterOuterAwait }
  | .parameterBinding => { f with topLevel := false }
  | .typeParameterModifiers => { f with permitConstModifier := true }
  | .functionBody kind =>
    { f.signature kind with
      topLevel := false, allowReturn := true, allowArrowReturn := true, decorator := false }
  | .conciseArrow isAsync =>
    { f with topLevel := false, yieldContext := false, awaitContext := isAsync, allowReturn := false }
  | .classBody exported =>
    { f with strict := true, awaitContext := exported || f.awaitContext, classMember := none }
  | .classModifiers => { f with permitConstModifier := true, stopAtStaticBlock := true }
  | .classMember mods => { f with classMember := some mods }
  | .classNamed => { f with ambient := f.ambient || f.classMember.any (·.declared) }
  | .objectMember => { f with classMember := none }
  | .fieldInitializer => { f with yieldContext := false, awaitContext := false, allowIn := true }
  | .staticBlock => { f with yieldContext := false, awaitContext := true, allowReturn := false }
  | .jsx entry => { f with jsxEntry := entry }
  | .type => { f with yieldContext := false, awaitContext := false }
  | .conditionalBound => { f with yieldContext := false, awaitContext := false, allowConditionalType := false }
  | .conditionalArm => { f with yieldContext := false, awaitContext := false, allowConditionalType := true }
  | .signatureReturn => { f with allowConditionalType := true }
  | .typeProbe => { f with typeProbe := true }
  | .jsdoc => { f with inJSDoc := true }
  | .disallowIn => { f with allowIn := false }
  | .allowIn => { f with allowIn := true }
  | .expression => { f with decorator := false, allowArrowReturn := true }
  | .freshAssignment => { f with allowArrowReturn := true }
  | .decorator => { f with decorator := true, permitConstModifier := false, stopAtStaticBlock := false }
  | .conditionalTrue => { f with allowIn := true, decorator := false, allowArrowReturn := false }
  | .strict => { f with strict := true }
  | .ambient => { f with ambient := true }
  | .withStatement => { f with inWithStatement := true }
  | .exportBody => { f with awaitContext := true }

def Context.enter (ctx : Context) (scope : Scope) : Context :=
  ⟨ctx.mode, ctx.flags.enter scope⟩

theorem Context.enter_mode (ctx : Context) (scope : Scope) :
    (ctx.enter scope).mode = ctx.mode := rfl

theorem Context.enter_jsx (ctx : Context) (parent : List (String × Source)) :
    let child := ctx.enter (.jsx (.child parent))
    let attr := child.enter (.jsx .attribute)
    let expr := attr.enter (.jsx .expression)
    child.flags.jsxEntry.goal = .jsxChild ∧ attr.flags.jsxEntry.goal = .jsxAttribute ∧
      expr.flags.jsxEntry.goal = .normal ∧ expr.flags.awaitContext = ctx.flags.awaitContext ∧
      expr.flags.yieldContext = ctx.flags.yieldContext ∧ expr.flags.allowIn = ctx.flags.allowIn ∧
      expr.enter (.jsx (.child parent)) = child := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Context.enter_externalModule (ctx : Context) (scope : Scope) :
    (ctx.enter scope).flags.externalModule = ctx.flags.externalModule := by
  cases scope <;> rfl

theorem Context.enter_ambient (ctx : Context) (scope : Scope) (h : ctx.flags.ambient = true) :
    (ctx.enter scope).flags.ambient = true := by
  cases scope <;> first | exact h | rfl | simp [Context.enter, ContextFlags.enter, h]

theorem Context.enter_strict (ctx : Context) (scope : Scope) (h : ctx.flags.strict = true) :
    (ctx.enter scope).flags.strict = true := by
  cases scope <;> first | exact h | rfl

theorem Context.enter_withStatement (ctx : Context) :
    (ctx.enter .withStatement).flags.inWithStatement = true := rfl

theorem Context.enter_classMember (ctx : Context) (mods : ClassMemberFlags) :
    let member := ctx.enter (.classMember mods)
    member.flags.ambient = ctx.flags.ambient ∧
    (member.enter .classNamed).flags.ambient = (ctx.flags.ambient || mods.declared) ∧
    (member.enter .objectMember).flags.classMember = none ∧
    (member.enter .classModifiers).flags.stopAtStaticBlock = true ∧
    ((member.enter .classModifiers).enter .decorator).flags.stopAtStaticBlock = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Context.enter_arrowReturn (ctx : Context) (isAsync : Bool) :
    let mid := ctx.enter .conditionalTrue
    (mid.enter (.conciseArrow isAsync)).flags.allowArrowReturn = false ∧
    (mid.enter .expression).flags.allowArrowReturn = true ∧
    (mid.enter .freshAssignment).flags = { mid.flags with allowArrowReturn := true } :=
  ⟨rfl, rfl, rfl⟩

theorem Context.enter_exportBody (ctx : Context) :
    (ctx.enter .exportBody).flags = { ctx.flags with awaitContext := true } := rfl

theorem Context.enter_inWithStatement (ctx : Context) (scope : Scope)
    (h : ctx.flags.inWithStatement = true) : (ctx.enter scope).flags.inWithStatement = true := by
  cases scope <;> first | exact h | rfl

theorem Context.enter_typeProbe (ctx : Context) (scope : Scope) :
    ((ctx.enter .typeProbe).enter scope).flags.typeProbe = true := by
  cases scope <;> rfl

theorem Context.enter_jsdoc (ctx : Context) (scope : Scope) :
    ((ctx.enter .jsdoc).enter scope).flags.inJSDoc = true := by
  cases scope <;> rfl

theorem Context.enter_signatureReturn (ctx : Context) :
    (ctx.enter .signatureReturn).flags.allowConditionalType = true ∧
    (ctx.enter .signatureReturn).flags.yieldContext = ctx.flags.yieldContext ∧
    (ctx.enter .signatureReturn).flags.awaitContext = ctx.flags.awaitContext ∧
    (ctx.enter .signatureReturn).enter .type = ctx.enter .conditionalArm :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Context.enter_indexParameters (ctx : Context) :
    let parameters := ctx.enter .indexParameters
    let binding := parameters.enter .parameterBinding
    let modifiers := parameters.enter .parameterModifiers
    binding.flags.awaitContext = ctx.flags.awaitContext ∧
    binding.flags.yieldContext = ctx.flags.yieldContext ∧
    modifiers.flags.awaitContext = false ∧
    modifiers.flags.yieldContext = ctx.flags.yieldContext :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Context.enter_parameterModifiers (ctx : Context) (kind : FunctionKind) :
    let parameters := ctx.enter (.parameters kind)
    let modifiers := parameters.enter .parameterModifiers
    modifiers.flags.awaitContext = ctx.flags.awaitContext ∧
    modifiers.flags.yieldContext = parameters.flags.yieldContext ∧
    modifiers.flags.topLevel = ctx.flags.topLevel :=
  ⟨rfl, rfl, rfl⟩

theorem Context.enter_declarationHead (ctx : Context) (exported : Option Bool) (isAsync : Bool)
    (kind : FunctionKind) :
    let head := ctx.enter (.declarationHead exported isAsync)
    head.flags.awaitContext = ctx.flags.awaitContext ∧
    head.flags.yieldContext = ctx.flags.yieldContext ∧
    head.enter (.parameters kind) = ctx.enter (.parameters kind) ∧
    head.enter (.functionBody kind) = ctx.enter (.functionBody kind) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Context.enter_functionName (ctx : Context) (kind : FunctionKind) :
    let name := ctx.enter (.functionName kind)
    let args := ctx.enter (.parameters kind)
    name.flags.yieldContext = (ctx.flags.yieldContext || args.flags.yieldContext) ∧
    name.flags.awaitContext = (ctx.flags.awaitContext || args.flags.awaitContext) :=
  ⟨rfl, rfl⟩

theorem Context.enter_parameterBinding (ctx : Context) (kind : FunctionKind) :
    let binding := (ctx.enter (.parameters kind)).enter .parameterBinding
    let body := ctx.enter (.functionBody kind)
    binding.flags.awaitContext = body.flags.awaitContext ∧
    binding.flags.yieldContext = body.flags.yieldContext ∧
    binding.flags.topLevel = false :=
  ⟨rfl, rfl, rfl⟩

theorem Context.enter_functionBody (ctx : Context) (kind : FunctionKind) :
    let inner := ctx.enter (.functionBody kind)
    inner.flags.yieldContext = (ctx.enter (.parameters kind)).flags.yieldContext ∧
    inner.flags.awaitContext = (ctx.enter (.parameters kind)).flags.awaitContext ∧
    inner.flags.topLevel = false ∧ inner.flags.allowReturn = true ∧ inner.flags.decorator = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Spec.TypeScript.Initial
