import Spec.TypeScript.JSDocEvalExpand
import Spec.TypeScript.JavaScript.Grammar

namespace Spec.TypeScript.Full.Read

open Initial
open JavaScript (Language specialize)

structure Input where
  bytes : Source
  entry : Option Nat
  language : Language

def Input.length (src : Input) : Nat := src.bytes.length

instance : Coe Input Source := ⟨Input.bytes⟩

def run {Out} (g : Grammar Out) (src : Input) : Nat → Call Out
  | 0 => fun _ _ _ => .fail .exhausted
  | d + 1 => fun r ctx pos =>
    if r = .jsdoc_parameter_type then
      let inside := Doc.run (specialize src.language g) src.bytes (d + 1) src.entry r ctx pos
      match src.entry with
      | none => Doc.expand src.bytes ctx.mode inside
      | some _ => inside
    else
      match specialize src.language g r with
      | none => .fail (.pending r)
      | some body => Doc.eval src.entry src.bytes (run g src d) ctx pos body

variable {Out : Rule → Type}

theorem run_plain (g : Grammar Out) (src : Source) (lang : Language) (d : Nat) :
    run g ⟨src, none, lang⟩ d = Initial.run (specialize lang g) src d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext r ctx pos
    rw [run]
    dsimp only
    by_cases h : r = .jsdoc_parameter_type
    · rw [ite_eq_left h]
      exact (Doc.run_expand (specialize lang g) src (d + 1) none r ctx pos).symm
    rw [ite_eq_right h, Initial.run, runFrom]
    dsimp only
    have off : jsdocEntry none r pos = none := by
      unfold jsdocEntry
      split <;> first | contradiction | rfl
    cases specialize lang g r with
    | none => rfl
    | some a =>
      simp only [off, ih, Doc.eval_plain, Initial.run, Form.inJSDoc]

theorem run_none (g : Grammar Out) (src : Source) (d : Nat) :
    run g ⟨src, none, .typescript⟩ d = Initial.run g src d := by
  rw [run_plain, JavaScript.specialize_typescript]

theorem run_some (g : Grammar Out) (src : Source) (lang : Language) (d p : Nat) :
    run g ⟨src, some p, lang⟩ d = Doc.run (specialize lang g) src d (some p) := by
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
    cases specialize lang g r with
    | none => rfl
    | some a =>
      rw [ih] <;> rfl

theorem run_enter (g : Grammar Out) (src : Source) (lang : Language) (d : Nat)
    (ctx : Context) (p : Nat) :
    run g ⟨src, none, lang⟩ d .jsdoc_parameter_type ctx p =
      Doc.expand src ctx.mode (run g ⟨src, some p, lang⟩ d .jsdoc_parameter_type ctx p) := by
  rw [run_plain, run_some, Initial.run, Doc.run_expand]
  cases d with
  | zero => rfl
  | succ d =>
    simp only [Doc.run, jsdocEntry]

end Spec.TypeScript.Full.Read
