import Proofs.TypeScript.Lexical.IdentifierUnit
import Spec.TypeScript.Lexical.NameInfo
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.name

open Spec.TypeScript

def specInfo (info : NameInfo) : Spec.TypeScript.NameInfo :=
  ⟨info.key.val, info.fixed, info.braced⟩

@[step]
theorem word_step_spec (key : U64) (code : U32) :
    word_step key code ⦃ r => r.val = wordStep key.val code.val ⦄ := by
  have hshift : (1#u64 <<< 55#i32) = ok 36028797018963968#u64 := by rfl
  unfold word_step wordStep
  split
  · subst key
    simp
  rw [hshift]
  simp
  split
  · have h : ¬ key.val < 36028797018963968 := by scalar_tac
    simp [h]
  have hk : 0 < key.val ∧ key.val < 36028797018963968 := by scalar_tac
  simp only [hk.1, hk.2, true_and]
  split
  · split
    · simp
      step as ⟨prod, hp⟩
      step as ⟨n, hn⟩
      have h := core.convert.num.FromU64U32.from_val_eq n
      simp [lift, *]
      step
      scalar_tac
    · have h : ¬ code.val ≤ 122 := by scalar_tac
      simp [h]
  · have h : ¬ 97 ≤ code.val := by scalar_tac
    simp [h]

@[step]
theorem add_spec (info : NameInfo) (unit : identifier.IdentifierUnit) :
    add info unit ⦃ r => specInfo r = (specInfo info).add (identifier.specUnit unit) ⦄ := by
  unfold add
  step as ⟨key, hk⟩
  cases h : unit.escape with
  | none => cases hf : info.fixed <;> cases hb : info.braced <;>
      simp [hf, hb, h, specInfo, identifier.specUnit, Spec.TypeScript.NameInfo.add, hk]
  | some e => cases e <;> cases hf : info.fixed <;> cases hb : info.braced <;>
      simp [hf, hb, h, specInfo, identifier.specUnit, Spec.TypeScript.NameInfo.add, hk, escape.specForm]

end seedbed_typescript.scanner.name
