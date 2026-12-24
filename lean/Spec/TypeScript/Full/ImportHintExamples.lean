import Spec.TypeScript.Full.ImportHints

namespace Spec.TypeScript.Full.ImportHintExamples

private def hints (text : String) : Option ImportHints :=
  let src := Initial.ascii text
  match readElement .ts .first 0 (Nat.zero_le src.length) with
  | .error _ => none
  | .ok e => if e.val.stop == src.length then some e.val.hints else none

example : hints "import 'm';" = some {} := by decide +kernel
example : hints "import('m');" = some ⟨true, false⟩ := by decide +kernel
example : hints "type X=import('m').X;" = some ⟨true, false⟩ := by decide +kernel
example : hints "import.defer;" = some {} := by decide +kernel
example : hints "import.defer('m');" = some ⟨true, false⟩ := by decide +kernel
example : hints "import.de\\u0066er<T>();" = some ⟨true, false⟩ := by decide +kernel
example : hints "import.foo;" = some ⟨false, true⟩ := by decide +kernel
example : hints "new.target;" = some {} := by decide +kernel
example : hints "await /import.meta/ + x;" = some ⟨false, true⟩ := by decide +kernel
example : hints "x < import.meta;" = some ⟨true, true⟩ := by decide +kernel
example : hints "x > import.meta;" = some ⟨false, true⟩ := by decide +kernel

end Spec.TypeScript.Full.ImportHintExamples
