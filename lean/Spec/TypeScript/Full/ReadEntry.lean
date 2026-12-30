import Spec.TypeScript.Full.ReadStage

namespace Spec.TypeScript.Full.Read

open Initial
open JavaScript (specialize typedAngle typedOnly)

def Input.entered (src : Input) (p : Nat) : Input :=
  { src with entry := jsdocEntry src.entry .jsdoc_parameter_type p }

def Input.leave {α : Type} (src : Input) (mode : Mode) (answer : Reply α) : Reply α :=
  match src.entry with
  | none => Doc.expand src.bytes mode answer
  | some _ => answer

theorem Input.entered_twice (src : Input) (p q : Nat) :
    (src.entered p).entered q = src.entered p := by
  rcases src with ⟨_, _ | _, _⟩ <;> rfl

theorem Input.leave_entered {α : Type} (src : Input) (p : Nat) (mode : Mode) (a : Reply α) :
    (src.entered p).leave mode a = a := by
  rcases src with ⟨_, _ | _, _⟩ <;> rfl

variable {Out : Rule → Type} {g : Grammar Out} {src : Input} {depth : Nat} {ctx : Context}
  {pos : Nat} {r : Rule} {extra : Rule → Bool}

theorem run_entered (g : Grammar Out) (src : Input) (d : Nat) (ctx : Context) (p : Nat) :
    run g src d .jsdoc_parameter_type ctx p =
      src.leave ctx.mode (run g (src.entered p) d .jsdoc_parameter_type ctx p) := by
  rcases src with ⟨bytes, _ | start, lang⟩
  · exact run_enter g bytes lang d ctx p
  · rfl

theorem run_doc_step {body : Grammar.body Out .jsdoc_parameter_type}
    (hb : g .jsdoc_parameter_type = some body) :
    run g src (depth + 1) .jsdoc_parameter_type ctx pos =
      src.leave ctx.mode (Doc.eval (src.entered pos).entry src.bytes
        (run g (src.entered pos) depth) ctx pos body) := by
  rw [run_entered]
  apply congrArg (src.leave ctx.mode)
  obtain ⟨p, hp⟩ : ∃ start, jsdocEntry src.entry .jsdoc_parameter_type pos = some start := by
    cases src.entry <;> exact ⟨_, rfl⟩
  simp only [Input.entered, hp, run_some]
  have body_eq : specialize src.language g .jsdoc_parameter_type = some body := hb
  simp only [Doc.run, body_eq, jsdocEntry]

theorem run_step {body : Grammar.body Out r}
    (hb : specialize src.language g r = some body) (ordinary : r ≠ .jsdoc_parameter_type) :
    run g src (depth + 1) r ctx pos = Read.eval src (run g src depth) ctx pos body := by
  simp only [run, ite_eq_right ordinary, hb, Read.eval]

theorem incremental_step (he : extra r = true) {body : Grammar.body Value r}
    (hb : JavaScript.grammar src.language r = some body) (ordinary : r ≠ .jsdoc_parameter_type) :
    run (incremental extra) src (depth + 1) r ctx pos =
      Read.eval src (run (incremental extra) src depth) ctx pos body := by
  refine run_step ?_ ordinary
  simpa only [JavaScript.grammar, specialize, incremental, Graph.restrict, he, Bool.or_true,
    ↓reduceIte] using hb

theorem run_typed {body : Grammar.body Out r} (hb : g r = some body) (typed : typedOnly r = true) :
    run g src (depth + 1) r ctx pos =
      if src.language.typed then Read.eval src (run g src depth) ctx pos body else .fail .miss := by
  have ordinary : r ≠ .jsdoc_parameter_type := by rintro rfl; contradiction
  cases ht : src.language.typed
  · simp only [run, ite_eq_right ordinary, specialize, typed, ht, hb]
    rfl
  · rw [ite_eq_left rfl]
    exact run_step (by simp [specialize, ht, hb]) ordinary

theorem incremental_typed (he : extra r = true) {body : Grammar.body Value r}
    (hb : grammar r = some body) (typed : typedOnly r = true) :
    run (incremental extra) src (depth + 1) r ctx pos =
      if src.language.typed then Read.eval src (run (incremental extra) src depth) ctx pos body
      else .fail .miss :=
  run_typed (by simp [incremental, Graph.restrict, he, hb]) typed

theorem run_angle {body : Grammar.body Out r} (hb : g r = some body) (angle : typedAngle r = true) :
    run g src (depth + 1) r ctx pos =
      if src.language.typed then Read.eval src (run g src depth) ctx pos body else .fail .miss :=
  run_typed hb (by simp [typedOnly, angle])

theorem incremental_angle (he : extra r = true) {body : Grammar.body Value r}
    (hb : grammar r = some body) (angle : typedAngle r = true) :
    run (incremental extra) src (depth + 1) r ctx pos =
      if src.language.typed then Read.eval src (run (incremental extra) src depth) ctx pos body
      else .fail .miss :=
  incremental_typed he hb (by simp [typedOnly, angle])

theorem incremental_pending (ha : available r = false) (he : extra r = false) :
    run (incremental extra) src depth r ctx pos =
      if depth = 0 then .fail .exhausted else .fail (.pending r) := by
  exact run_missing (by simp [incremental, Graph.restrict, ha, he])

theorem forward_answer (src : Input) (ctx : Context) (r : Rule) (d p : Nat)
    (off : extra r ≠ true) :
    run (incremental extra) src d r ctx p = run stage src d r ctx p := by
  rw [run_stage]
  cases ha : available r with
  | false => exact incremental_pending ha (Bool.eq_false_iff.mpr off)
  | true => rw [incremental_available ha, ite_eq_left rfl]

end Spec.TypeScript.Full.Read
