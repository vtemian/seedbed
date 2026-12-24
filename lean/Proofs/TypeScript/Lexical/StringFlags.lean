import Proofs.TypeScript.Lexical.StringCharacter
import Spec.TypeScript.Lexical.StringFlags
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

def specFlags (flags : StringFlags) : Spec.TypeScript.StringFlags :=
  ⟨flags.fixed, flags.braced, flags.hex⟩

@[step]
theorem add_spec (flags : StringFlags) (unit : string_escape.StringUnit) :
    add flags unit ⦃ r => specFlags r = (specFlags flags).add (string_escape.specUnit unit) ⦄ := by
  obtain ⟨fixed, braced, hex⟩ := flags
  obtain ⟨value, next, kind⟩ := unit
  cases fixed <;> cases braced <;> cases hex <;> cases kind <;> simp [add] <;> rfl

@[step]
theorem string_start_spec (src : Slice U8) (pos : Usize) :
    string_start src pos ⦃ r =>
      r.map (fun p => (specQuote p.1, p.2.val)) =
        Spec.TypeScript.stringStart (specSource src) pos.val ⦄ := by
  unfold string_start Spec.TypeScript.stringStart
  step as ⟨single, hs⟩
  rw [← hs]
  cases single with
  | some start => simp [specQuote]
  | none =>
    simp
    step as ⟨double, hd⟩
    rw [← hd]
    cases double <;> simp [specQuote]

end seedbed_typescript.scanner.string
