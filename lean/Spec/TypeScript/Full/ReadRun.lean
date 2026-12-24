import Spec.TypeScript.JSDocEvalExpand

namespace Spec.TypeScript.Full.Read

open Initial

structure Input where
  bytes : Source
  entry : Option Nat

def Input.length (src : Input) : Nat := src.bytes.length

instance : Coe Input Source := ⟨Input.bytes⟩

def run {Out} (g : Grammar Out) (src : Input) : Nat → Call Out
  | 0 => fun _ _ _ => .fail .exhausted
  | d + 1 => fun r ctx pos =>
    if r = .jsdoc_parameter_type then
      let inside := Doc.run g src.bytes (d + 1) src.entry r ctx pos
      match src.entry with
      | none => Doc.expand src.bytes ctx.mode inside
      | some _ => inside
    else
      match g r with
      | none => .fail (.pending r)
      | some body => Doc.eval src.entry src.bytes (run g src d) ctx pos body

variable {Out : Rule → Type}

theorem run_none (g : Grammar Out) (src : Source) (d : Nat) :
    run g ⟨src, none⟩ d = Initial.run g src d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext r ctx pos
    rw [run]
    dsimp only
    by_cases h : r = .jsdoc_parameter_type
    · rw [ite_eq_left h]
      exact (Doc.run_expand g src (d + 1) none r ctx pos).symm
    rw [ite_eq_right h, Initial.run, runFrom]
    dsimp only
    have off : jsdocEntry none r pos = none := by
      unfold jsdocEntry
      split <;> first | contradiction | rfl
    cases g r with
    | none => rfl
    | some a =>
      simp only [off, ih, Doc.eval_plain, Initial.run, Form.inJSDoc]

theorem run_some (g : Grammar Out) (src : Source) (d p : Nat) :
    run g ⟨src, some p⟩ d = Doc.run g src d (some p) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext r ctx pos
    rw [run]
    dsimp only
    by_cases h : r = .jsdoc_parameter_type
    · rw [ite_eq_left h]
    rw [ite_eq_right h, Doc.run]
    dsimp only
    cases g r with
    | none => rfl
    | some a =>
      rw [ih] <;> rfl

theorem run_enter (g : Grammar Out) (src : Source) (d : Nat) (ctx : Context) (p : Nat) :
    run g ⟨src, none⟩ d .jsdoc_parameter_type ctx p =
      Doc.expand src ctx.mode (run g ⟨src, some p⟩ d .jsdoc_parameter_type ctx p) := by
  rw [run_none, run_some, Initial.run, Doc.run_expand]
  cases d with
  | zero => rfl
  | succ d =>
    simp only [Doc.run, jsdocEntry]

end Spec.TypeScript.Full.Read
