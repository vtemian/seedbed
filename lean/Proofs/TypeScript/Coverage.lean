import Proofs.TypeScript.Source
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

theorem coverage.read_byte : ∀ (src : Slice U8) (pos : Usize),
    source.read_byte src pos ⦃ r =>
      r.map specByteStep = Spec.TypeScript.readByte (specSource src) pos.val ⦄ :=
  @source.read_byte_spec

open Lean in
run_cmd do
  let env ← getEnv
  let required := [
    (``seedbed_typescript.source.read_byte_spec, `Proofs.TypeScript.Source),
    (``seedbed_typescript.coverage.read_byte, `Proofs.TypeScript.Coverage)]
  for (decl, expectedModule) in required do
    let .thmInfo _ ← getConstInfo decl | throwError "{decl} must be a theorem"
    let actualModule := match env.getModuleIdxFor? decl with
      | some i => env.header.moduleNames[i]!
      | none => env.mainModule
    unless actualModule == expectedModule do
      throwError "Expected {decl} in {expectedModule}"
    for dep in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected assumption {dep} in {decl}"

end seedbed_typescript
