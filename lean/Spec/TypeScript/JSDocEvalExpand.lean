import Spec.TypeScript.JSDocShapes
import Spec.TypeScript.JSDocEvalTerminal

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α : Type} {src : Source} {mode : Mode}

theorem expand_gather {f g : Nat → Reply α} (eq : ∀ p, f p = expand src mode (g p))
    (p n : Nat) : gather f p n = expand src mode (gather g p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [gather, gather, eq]
    cases g p with
    | fail why => cases why <;> rfl
    | hit x q tr =>
      simp only [expand]
      split
      · rfl
      rw [ih]
      cases gather g q n <;> simp only [expand, expand_append]

theorem expand_through (done : α → Bool) {f g : Nat → Reply α}
    (eq : ∀ p, f p = expand src mode (g p)) (p n : Nat) :
    gatherThrough done f p n = expand src mode (gatherThrough done g p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [gatherThrough, gatherThrough, eq]
    cases g p with
    | fail why => rfl
    | hit x q tr =>
      simp only [expand]
      split
      · rfl
      split
      · rfl
      rw [ih]
      cases gatherThrough done g q n <;> simp only [expand, expand_append]

theorem eval_expand {raw packed : Call Out}
    (hs : ∀ s (c : Context) p, raw s c p = expand src c.mode (packed s c p))
    (entry : Option Nat) (ctx : Context) (pos : Nat) (a : Form Out r α) :
    Initial.eval src raw ctx pos (a.inJSDoc entry) =
      expand src ctx.mode (eval entry src packed ctx pos a) := by
  induction a generalizing ctx pos
  case here | context | source => cases entry <;> rfl
  case ref s => cases entry <;> exact hs s ctx pos
  case peek => exact peek_expand ..
  case tok => exact tok_expand ..
  case name => exact name_expand ..
  case numberAhead => exact number_expand ..
  case stringAhead => exact string_expand ..
  case malformedToken => exact malformed_expand ..
  case within scope a ih =>
    rw [shape_within, Initial.eval, eval]
    exact ih (ctx.enter scope) pos
  case many a ih =>
    rw [shape_many, Initial.eval, eval]
    exact expand_gather (fun p => ih ctx p) _ _
  case through done a ih =>
    rw [shape_through, Initial.eval, eval]
    exact expand_through done (fun p => ih ctx p) _ _
  case seq a b il ir =>
    rw [shape_seq, Initial.eval, eval, il]
    cases eval entry src packed ctx pos a with
    | fail => rfl
    | hit x q tr =>
      dsimp only [expand]
      rw [ir]
      cases eval entry src packed ctx q b <;> simp only [expand, expand_append]
  case scopedSeq scope a b il ir =>
    rw [shape_scopedSeq, Initial.eval, eval, il]
    cases eval entry src packed ctx pos a with
    | fail => rfl
    | hit x q tr =>
      dsimp only [expand]
      rw [ir]
      cases eval entry src packed (ctx.enter (scope x)) q b <;>
        simp only [expand, Context.enter_mode, expand_append]
  case suffix allow a b il ir =>
    rw [shape_suffix, Initial.eval, eval, il]
    cases eval entry src packed ctx pos a with
    | fail => rfl
    | hit x q tr =>
      dsimp only [expand]
      split
      · rw [ir]
        cases eval entry src packed ctx q b with
        | fail why => cases why <;> rfl
        | hit => simp only [expand, expand_append]
      · rfl
  case map _ a ih =>
    rw [shape_map, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a <;> rfl
  case look a ih =>
    rw [shape_look, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a <;> rfl
  case observe a ih =>
    rw [shape_observe, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a <;> rfl
  case tag label a ih =>
    rw [shape_tag, Initial.eval, eval]
    split
    · rw [ih]
      cases eval entry src packed ctx pos a <;> rfl
    · rfl
  case guard f a ih =>
    rw [shape_guard, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a with
    | fail => rfl
    | hit => dsimp only [expand]; split <;> rfl
  case validate f a ih =>
    rw [shape_validate, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a with
    | fail => rfl
    | hit x q tr => dsimp only [expand]; cases f ctx x <;> rfl
  case choice a b il ir =>
    rw [shape_choice, Initial.eval, eval, il, ir]
    cases eval entry src packed ctx pos a with
    | fail why => cases why <;> rfl
    | hit => rfl
  case attempt a ih =>
    rw [shape_attempt, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a <;> rfl
  case cut a ih =>
    rw [shape_cut, Initial.eval, eval, ih]
    cases eval entry src packed ctx pos a with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem run_expand (g : Grammar Out) (src : Source) (d : Nat) (entry : Option Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    Initial.runFrom g src d entry r ctx pos = expand src ctx.mode (run g src d entry r ctx pos) := by
  induction d generalizing entry r ctx pos with
  | zero => rfl
  | succ d ih =>
    simp only [Initial.runFrom, run]
    cases g r with
    | none => rfl
    | some body => exact eval_expand (ih (jsdocEntry entry r pos)) _ _ _ _

theorem run_hit {g : Grammar Out} {d : Nat} {entry : Option Nat} {s : Rule}
    {ctx : Context} {pos stop : Nat} {v : Out s} {tr : Derivation}
    (h : run g src d entry s ctx pos = .hit v stop tr) :
    Initial.runFrom g src d entry s ctx pos = .hit v stop (expandTrace src ctx.mode tr) := by
  rw [run_expand, h]
  rfl

theorem run_fail_iff {g : Grammar Out} {d : Nat} {entry : Option Nat} {s : Rule}
    {ctx : Context} {pos : Nat} {why : Failure} :
    Initial.runFrom g src d entry s ctx pos = .fail why ↔ run g src d entry s ctx pos = .fail why := by
  rw [run_expand]
  cases run g src d entry s ctx pos <;> simp [expand]

end Spec.TypeScript.Initial.Doc
