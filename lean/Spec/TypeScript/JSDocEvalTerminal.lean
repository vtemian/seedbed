import Spec.TypeScript.JSDocTerminals

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α : Type}
  (src : Source) (raw packed : Call Out) (ctx : Context) (pos : Nat) (entry : Option Nat)

theorem peek_expand (goal : Goal) :
    Initial.eval (owner := r) src raw ctx pos ((Form.peek goal).inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos (.peek goal)) := by
  cases entry with
  | none =>
    rw [eval_plain, Initial.eval]
    simp only [Form.inJSDoc, Initial.eval]
    cases Initial.scan src pos goal ctx.mode <;> rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, eval_peek, eval]
    cases Reader.scan ⟨ctx.mode, some p⟩ src pos goal <;> rfl

theorem tok_expand (goal : Goal) (k : TokenKind) :
    Initial.eval (owner := r) src raw ctx pos ((Form.tok goal k).inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos (.tok goal k)) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    cases hs : Initial.scan src pos goal ctx.mode with
    | error => rfl
    | ok t =>
      split
      · simp [expand, expandTrace, expand_plain hs]
      · rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, eval_token, eval, terminal, Reader.scan]
    cases hs : Reader.read ⟨ctx.mode, some p⟩ src pos goal with
    | error => rfl
    | ok x =>
      simp only [accepted, checkKind]
      split
      · simp [expand, expandTrace, expand_read hs]
      · rfl

theorem name_expand (goal : Goal) (role : NameRole) :
    Initial.eval (owner := r) src raw ctx pos ((Form.name goal role).inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos (.name goal role)) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    cases hs : Initial.scan src pos goal ctx.mode with
    | error => rfl
    | ok t =>
      split
      · split
        · rfl
        · simp [expand, expandTrace, expand_plain hs]
      · rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, eval_name, eval, terminal, Reader.scan]
    cases hs : Reader.read ⟨ctx.mode, some p⟩ src pos goal with
    | error => rfl
    | ok x =>
      simp only [accepted, checkName]
      split
      · split
        · rfl
        · simp [expand, expandTrace, expand_read hs]
      · rfl

theorem number_expand :
    Initial.eval (owner := r) src raw ctx pos (Form.numberAhead.inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos .numberAhead) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    split <;> rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, (eval_observations (r := r) src raw ctx pos p).1, eval]
    split <;> rfl

theorem string_expand :
    Initial.eval (owner := r) src raw ctx pos (Form.stringAhead.inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos .stringAhead) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    split <;> rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, (eval_observations (r := r) src raw ctx pos p).2.1, eval]
    split <;> rfl

theorem malformed_expand :
    Initial.eval (owner := r) src raw ctx pos (Form.malformedToken.inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos .malformedToken) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    split <;> rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, (eval_observations (r := r) src raw ctx pos p).2.2, eval]
    split <;> rfl

end Spec.TypeScript.Initial.Doc
