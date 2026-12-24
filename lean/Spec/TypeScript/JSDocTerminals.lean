import Spec.TypeScript.JSDocEval

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α : Type}
  (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)

theorem eval_prefix (entry : Nat) :
    Initial.eval (owner := r) src call ctx pos (jsdocPrefix entry) =
      let star := Reader.star ⟨ctx.mode, some entry⟩ src pos
      .hit star (shifted pos star) { tokens := star.toList } := by
  by_cases gt : entry < pos
  · cases h : Initial.scan src pos .normal ctx.mode with
    | error => simp [jsdocPrefix, leadingAsterisk, opt, Initial.eval, tok, gt, h, Failure.speculate,
        Reader.star, takeStar, shifted]
    | ok t =>
      by_cases kind : t.kind = .star
      · cases hb : t.precedingLineBreak <;>
          simp [jsdocPrefix, leadingAsterisk, opt, Initial.eval, tok, gt, h, kind, hb,
            Failure.speculate, Reader.star, takeStar, shifted, Derivation.append]
      · simp [jsdocPrefix, leadingAsterisk, opt, Initial.eval, tok, gt, h, kind,
          Failure.speculate, Reader.star, takeStar, shifted]
  · simp [jsdocPrefix, opt, Initial.eval, gt, Failure.speculate, Reader.star, shifted]

theorem eval_probe (entry : Nat) (a : Form Out r α) :
    Initial.eval src call ctx pos (jsdocProbe entry a) =
      match Initial.eval src call ctx (Reader.probe ⟨ctx.mode, some entry⟩ src pos) a with
      | .fail why => .fail why
      | .hit x _ _ => .hit x pos {} := by
  rw [jsdocProbe, Initial.eval, Initial.eval, Initial.eval, eval_prefix]
  unfold Reader.probe
  dsimp only
  cases Initial.eval src call ctx
    (shifted pos (Reader.star ⟨ctx.mode, some entry⟩ src pos)) a <;> rfl

theorem eval_observations (entry : Nat) :
    let d : Reader := ⟨ctx.mode, some entry⟩
    Initial.eval (owner := r) src call ctx pos (jsdocProbe entry .numberAhead) =
        (if numberAhead src (d.probe src pos) then .hit () pos {} else .fail .miss) ∧
    Initial.eval (owner := r) src call ctx pos (jsdocProbe entry .stringAhead) =
        (match stringAhead src (d.probe src pos) with
        | some x => .hit x pos {}
        | none => .fail .miss) ∧
    Initial.eval (owner := r) src call ctx pos (jsdocProbe entry .malformedToken) =
        (match malformedToken src (d.probe src pos) ctx.mode with
        | some x => .hit x pos {}
        | none => .fail .miss) := by
  dsimp only
  constructor
  · rw [eval_probe, Initial.eval]
    cases numberAhead src (Reader.probe ⟨ctx.mode, some entry⟩ src pos) <;> rfl
  constructor
  · rw [eval_probe, Initial.eval]
    cases stringAhead src (Reader.probe ⟨ctx.mode, some entry⟩ src pos) <;> rfl
  · rw [eval_probe, Initial.eval]
    cases malformedToken src (Reader.probe ⟨ctx.mode, some entry⟩ src pos) ctx.mode <;> rfl

theorem eval_peek (entry : Nat) (goal : Goal) :
    Initial.eval (owner := r) src call ctx pos (.observe (jsdocToken entry goal (.peek goal))) =
      match Reader.scan ⟨ctx.mode, some entry⟩ src pos goal with
      | .error e => .fail (.lexical e)
      | .ok t => .hit t pos {} := by
  by_cases child : goal = .jsxChild
  · subst goal
    rw [scan_child, jsdocToken, ite_eq_left rfl, Initial.eval, Initial.eval]
    cases Initial.scan src pos .jsxChild ctx.mode <;> rfl
  rw [jsdocToken, ite_eq_right child, Initial.eval, Initial.eval, Initial.eval, eval_prefix,
    Reader.scan, Reader.read, ite_eq_right child]
  dsimp only
  rw [Initial.eval]
  cases Initial.scan src
    (shifted pos (Reader.star ⟨ctx.mode, some entry⟩ src pos)) goal ctx.mode <;> rfl

def accepted (x : Packet) (k : Token → Option Failure) : Reply Token :=
  match k x.logical with
  | none => .hit x.logical x.logical.span.stop { tokens := x.tokens }
  | some e => .fail e

def checkKind (k : TokenKind) (t : Token) : Option Failure :=
  if t.kind = k ∧ t.kind ≠ .eof then none else some .miss

def checkName (g : Goal) (role : NameRole) (t : Token) : Option Failure :=
  if role.accepts t.kind ∧ t.kind ≠ .eof then
    if jsxEscape g t.flags then some (.syntaxError t.span.start) else none
  else some .miss

def terminal (d : Reader) (src : Source) (pos : Nat) (g : Goal)
    (test : Token → Option Failure) : Reply Token :=
  match d.read src pos g with
  | .error e => .fail (.lexical e)
  | .ok x => accepted x test

theorem eval_token (entry : Nat) (goal : Goal) (k : TokenKind) :
    Initial.eval (owner := r) src call ctx pos (jsdocToken entry goal (.tok goal k)) =
      terminal ⟨ctx.mode, some entry⟩ src pos goal (checkKind k) := by
  by_cases child : goal = .jsxChild
  · subst goal
    rw [jsdocToken, ite_eq_left rfl, Initial.eval, terminal, Reader.read, ite_eq_left rfl]
    simp only [shifted]
    cases Initial.scan src pos .jsxChild ctx.mode with
    | error => rfl
    | ok t =>
      by_cases accept : t.kind = k ∧ t.kind ≠ .eof <;>
        simp only [finish, accepted, checkKind, Packet.logical, withAsterisk] <;>
        first
          | erw [ite_eq_left accept, ite_eq_left accept] <;> rfl
          | erw [ite_eq_right accept, ite_eq_right accept] <;> rfl
  rw [jsdocToken, ite_eq_right child, Initial.eval, Initial.eval, eval_prefix, terminal, Reader.read,
    ite_eq_right child]
  dsimp only
  rw [Initial.eval]
  generalize Reader.star ⟨ctx.mode, some entry⟩ src pos = star
  cases Initial.scan src (shifted pos star) goal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases accept : t.kind = k ∧ t.kind ≠ .eof <;> cases star <;>
      simp only [finish, accepted, checkKind, Packet.logical, withAsterisk] <;>
      first
          | erw [ite_eq_left accept, ite_eq_left accept] <;> rfl
          | erw [ite_eq_right accept, ite_eq_right accept] <;> rfl

theorem eval_name (entry : Nat) (goal : Goal) (role : NameRole) :
    Initial.eval (owner := r) src call ctx pos (jsdocToken entry goal (.name goal role)) =
      terminal ⟨ctx.mode, some entry⟩ src pos goal (checkName goal role) := by
  by_cases child : goal = .jsxChild
  · subst goal
    rw [jsdocToken, ite_eq_left rfl, Initial.eval, terminal, Reader.read, ite_eq_left rfl]
    simp only [shifted]
    cases Initial.scan src pos .jsxChild ctx.mode with
    | error => rfl
    | ok t =>
      by_cases accept : role.accepts t.kind ∧ t.kind ≠ .eof <;>
        by_cases escaped : jsxEscape .jsxChild t.flags = true <;>
        simp only [finish, accepted, checkName, Packet.logical, withAsterisk, escaped, ↓reduceIte] <;>
      first | simp only [ite_eq_left accept] <;> rfl | simp only [ite_eq_right accept] <;> rfl
  rw [jsdocToken, ite_eq_right child, Initial.eval, Initial.eval, eval_prefix, terminal, Reader.read,
    ite_eq_right child]
  dsimp only
  rw [Initial.eval]
  generalize Reader.star ⟨ctx.mode, some entry⟩ src pos = star
  cases Initial.scan src (shifted pos star) goal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases accept : role.accepts t.kind ∧ t.kind ≠ .eof <;>
      by_cases escaped : jsxEscape goal t.flags = true <;> cases star <;>
      simp only [finish, accepted, checkName, Packet.logical, withAsterisk, escaped, ↓reduceIte] <;>
      first | simp only [ite_eq_left accept] <;> rfl | simp only [ite_eq_right accept] <;> rfl

end Spec.TypeScript.Initial.Doc
