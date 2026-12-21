import Proofs.TypeScript.Parser.NameRole
import Proofs.TypeScript.Parser.TypeStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

private def reservedReference (ctx : Context) : ScanResult → Bool
  | .error _ => false
  | .ok t => NameRole.genericType.accepts t.kind && !typeArgumentName ctx t.kind

private theorem eval_type_argument (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    eval src call ctx pos typeArgument =
      if reservedReference ctx (scan src pos .normal ctx.mode) then .fail .miss
      else call .type ctx pos := by
  simp only [typeArgument, opt, eval, jsxEscape, show (Goal.normal == .jsxTag) = false by rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hr : call .type ctx pos <;> cases scan src pos .normal ctx.mode with
  | error => simp [Failure.speculate, reservedReference, hr, Derivation.append]
  | ok t =>
    by_cases h : NameRole.genericType.accepts t.kind = true
    · have he := NameRole.accepts_ne_eof h
      cases ha : typeArgumentName ctx t.kind <;>
        simp [h, he, ha, Failure.speculate, reservedReference, hr, Derivation.append]
    · simp [h, Failure.speculate, reservedReference, hr, Derivation.append]

private theorem reserved_reference_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    reserved_reference src pos mode ⦃ r => r = reservedReference (.root (specMode mode))
      (scan (specSource src) pos.val .normal (specMode mode)) ⦄ := by
  unfold reserved_reference
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [← hi]
  cases item with
  | Err e => simp [specScan, reservedReference]
  | Ok x =>
    step with name_role.NameRole.accepts_spec .GenericType x.kind as ⟨generic, hg⟩
    change generic = NameRole.genericType.accepts (specToken x).kind at hg
    cases generic
    · simp [specScan, reservedReference, ← hg]
    · simp only [↓reduceIte]
      step with name_role.NameRole.accepts_spec .Ordinary x.kind as ⟨ordinary, ho⟩
      change ordinary = NameRole.ordinary.accepts (specToken x).kind at ho
      cases ordinary <;> simp [specScan, reservedReference, typeArgumentName_root, ← hg, ← ho]

theorem type_argument_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (ih : TypeSpec src depth) :
    type_argument src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (eval (specSource src) (run grammar (specSource src) depth.val)
        (.root (specMode s.mode)) pos.val Initial.typeArgument) ⦄ := by
  unfold type_argument
  step with reserved_reference_spec src pos s.mode as ⟨found, hf⟩
  rw [eval_type_argument, ← hf]
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih s pos h
  · simp [NodePost, Post, h]

end seedbed_typescript.parser.types
