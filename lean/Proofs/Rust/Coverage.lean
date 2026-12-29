import Proofs.Rust.Input
open Aeneas Aeneas.Std Result

namespace seedbed_rust

theorem coverage.read_byte : ∀ (src : Slice U8) (pos : Usize),
    input.read_byte src pos ⦃ r =>
      r.map specByteStep = Spec.Rust.readByte (specSource src) pos.val ⦄ :=
  @input.read_byte_spec

theorem coverage.normalized_byte : ∀ (src : Slice U8) (pos : Usize),
    input.normalized_byte src pos ⦃ r =>
      r.map specByteStep = Spec.Rust.normalizedByte (specSource src) pos.val ⦄ :=
  @input.normalized_byte_spec

open Lean in
run_cmd do
  let env ← getEnv
  let checkModule (decl expected : Name) : Elab.Command.CommandElabM Unit := do
    let some i := env.getModuleIdxFor? decl | throwError "Missing import for {decl}"
    unless env.header.moduleNames[i]! == expected do
      throwError "Expected {decl} in {expected}"
  for (fn, witness) in [(``input.read_byte, ``coverage.read_byte),
      (``input.normalized_byte, ``coverage.normalized_byte)] do
    let proof := fn.appendAfter "_spec"
    checkModule fn `SeedbedRust.Funs
    checkModule proof `Proofs.Rust.Input
    let .defnInfo _ ← getConstInfo fn | throwError "Expected a definition for {fn}"
    let .thmInfo p ← getConstInfo proof | throwError "Expected a theorem for {proof}"
    let .thmInfo w ← getConstInfo witness | throwError "Expected a theorem for {witness}"
    unless w.type.consumeMData.eqv p.type.consumeMData && w.value.consumeMData.isConstOf proof do
      throwError "Incorrect witness for {proof}"
    for dep in ← collectAxioms witness do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected assumption {dep} in {witness}"

end seedbed_rust
