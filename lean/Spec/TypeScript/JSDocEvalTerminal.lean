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
      by_cases accept : t.kind = k ∧ t.kind ≠ .eof
      · simp [ite_eq_left accept, expand, expandTrace, expand_plain hs]
      · simp only [ite_eq_right accept, expand]
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, eval_token, eval, terminal, Reader.scan]
    cases hs : Reader.read ⟨ctx.mode, some p⟩ src pos goal with
    | error => rfl
    | ok x =>
      have tokens : expandToken src ctx.mode x.logical = x.tokens := expand_read (d := ⟨ctx.mode, some p⟩) (pos := pos) (goal := goal) hs
      by_cases accept : x.logical.kind = k ∧ x.logical.kind ≠ .eof
      · simp [accepted, checkKind, ite_eq_left accept, expand, expandTrace, tokens]
      · simp only [accepted, checkKind, ite_eq_right accept, expand]

theorem name_expand (goal : Goal) (role : NameRole) :
    Initial.eval (owner := r) src raw ctx pos ((Form.name goal role).inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos (.name goal role)) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    cases hs : Initial.scan src pos goal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases accept : role.accepts t.kind ∧ t.kind ≠ .eof
      · by_cases escaped : jsxEscape goal t.flags = true <;>
          simp [ite_eq_left accept, escaped, expand, expandTrace, expand_plain hs]
      · simp only [ite_eq_right accept, expand]
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, eval_name, eval, terminal, Reader.scan]
    cases hs : Reader.read ⟨ctx.mode, some p⟩ src pos goal with
    | error => rfl
    | ok x =>
      have tokens : expandToken src ctx.mode x.logical = x.tokens := expand_read (d := ⟨ctx.mode, some p⟩) (pos := pos) (goal := goal) hs
      by_cases accept : role.accepts x.logical.kind ∧ x.logical.kind ≠ .eof
      · by_cases escaped : jsxEscape goal x.logical.flags = true <;>
          simp [accepted, checkName, ite_eq_left accept, escaped, expand, expandTrace, tokens]
      · simp only [accepted, checkName, ite_eq_right accept, expand]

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
    cases stringAhead src (Reader.probe ⟨ctx.mode, some p⟩ src pos) <;> rfl

theorem malformed_expand :
    Initial.eval (owner := r) src raw ctx pos (Form.malformedToken.inJSDoc entry) =
      expand src ctx.mode (eval (owner := r) entry src packed ctx pos .malformedToken) := by
  cases entry with
  | none =>
    rw [eval_plain, Form.inJSDoc, Initial.eval, Initial.eval]
    split <;> rfl
  | some p =>
    rw [Form.inJSDoc, Form.jsdoc, (eval_observations (r := r) src raw ctx pos p).2.2, eval]
    cases malformedToken src (Reader.probe ⟨ctx.mode, some p⟩ src pos) ctx.mode <;> rfl

end Spec.TypeScript.Initial.Doc
