import Lean.Elab.Tactic.Basic
import Proofs.TypeScript.View
open Aeneas Aeneas.Std

namespace seedbed_typescript

open Spec.TypeScript

def specMode : token.Mode → Mode
  | .Ts => .ts
  | .Tsx => .tsx

def specGoal : token.Goal → Goal
  | .Normal => .normal
  | .Regex => .regex
  | .TypeDelimiter => .typeDelimiter
  | .JsxTag => .jsxTag
  | .TemplateStart => .templateStart
  | .TemplateContinuation => .templateContinuation
  | .TaggedTemplateContinuation => .taggedTemplateContinuation
  | .JsxChild => .jsxChild
  | .JsxAttribute => .jsxAttribute
  | .JsdocNamepath => .jsdocNamepath

open Lean in
def specTokenKind : token.TokenKind → TokenKind := by
  run_tac
    let rust ← getConstInfoInduct ``token.TokenKind
    let spec ← getConstInfoInduct ``TokenKind
    unless rust.ctors.map (·.getString!) == spec.ctors.map (·.getString!.capitalize) do
      throwError "Rust TokenKind constructors must match the capitalized Lean names in order"
    let motive := mkLambda `_ BinderInfo.default (mkConst rust.name) (mkConst spec.name)
    let cases := mkApp2 (mkConst ``token.TokenKind.casesOn [1]) motive (mkBVar 0)
    let body := mkAppN cases (spec.ctors.toArray.map fun c => mkConst c)
    Elab.Tactic.closeMainGoal `specTokenKind (mkLambda `kind BinderInfo.default (mkConst rust.name) body)

def specLexeme (x : token.TokenKind × Usize) : TokenKind × Nat :=
  (specTokenKind x.1, x.2.val)

def specFlags (flags : token.TokenFlags) : TokenFlags :=
  ⟨flags.fixed, flags.braced⟩

def specToken (t : token.Token) : Token :=
  ⟨specTokenKind t.kind, specSpan t.span, t.leading.val.map specTrivia, specGoal t.goal,
    specFlags t.flags⟩

def specScan : core.result.Result token.Token error.LexError → ScanResult
  | .Ok t => .ok (specToken t)
  | .Err e => .error (specLexError e)

end seedbed_typescript
