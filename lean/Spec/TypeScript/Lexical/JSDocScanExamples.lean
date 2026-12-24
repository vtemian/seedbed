import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Initial

open Spec.Lexical (utf8_text)

private def path (text : String) (stop : Nat) (flags : TokenFlags := .plain) : Prop :=
  scan (utf8_text text) 0 .jsdocNamepath .ts =
    .ok ⟨.jsdocNamepath, ⟨0, stop⟩, [], .jsdocNamepath, flags⟩

private instance (text : String) (stop : Nat) (flags : TokenFlags) :
    Decidable (path text stop flags) := by unfold path; infer_instance

example : path "module" 6 ∧ path "module ," 6 ∧ path "module/**/}" 6 := by decide +kernel
example : path "module:pkg.T)" 13 ∧ path "module:pkg.T ,U" 12 := by decide +kernel
example : path "module 'a,b}'#foo," 17 ∧ path "module/*,*/x," 12 := by decide +kernel
example : path "module\n* :pkg.T," 15 ∧ path "module:\n* pkg.T," 9 := by decide +kernel
example : path "module\n** :pkg.T," 9 ∧ path "module\n*= :pkg.T," 9 := by decide +kernel
example : path "module\n* * :pkg.T," 10 := by decide +kernel
example : path "m\\u006fdule:pkg," 15 ⟨true, false⟩ := by decide +kernel
example : path "module:x\\u{30}," 14 ∧ path "module:\\u{30}," 12 := by decide +kernel
example : scan (ascii "module:\\u{61,") 0 .jsdocNamepath .tsx =
    .error ⟨.unterminatedUnicodeEscape, 12⟩ := by decide +kernel
example : scan (ascii "module/*") 0 .jsdocNamepath .ts =
    .error ⟨.unterminatedComment, 8⟩ := by decide +kernel
example : scan (ascii "moduleX:pkg") 0 .jsdocNamepath .tsx =
    .ok ⟨.identifier, ⟨0, 7⟩, [], .jsdocNamepath, .plain⟩ := by decide +kernel
example : scan (ascii "module:pkg.T") 0 .normal .ts =
    .ok ⟨.kwModule, ⟨0, 6⟩, [], .normal, .plain⟩ := by decide +kernel

end Spec.TypeScript.Initial
