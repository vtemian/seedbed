import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Lexical.Scan
import Proofs.TypeScript.Parser.ReaderProbeError
import Spec.TypeScript.Full.TypeAheadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_ahead

open Spec.TypeScript

def acceptMalformed (grouped : Bool) (x : Option Initial.MalformedKind) : Bool :=
  if grouped then x.isSome else x.any (· != .privateName)

private theorem recognized_eq {src : Source} {pos : Nat} {first : source.ByteStep}
    (e : error.LexError) (read : readByte src pos = some (specByteStep first)) :
    recognized e first.value = ok (Initial.recognizedTokenError src pos (specLexError e).kind) := by
  obtain ⟨byte, atStart, step⟩ := Option.map_eq_some_iff.mp read
  have same : byte = first.value.val := congrArg ByteStep.value step
  subst byte
  cases e <;> simp [recognized, Initial.recognizedTokenError, specLexError, atStart, scanner.u8_eq_iff]
  by_cases hash : first.value.val = 35 <;> simp [hash]

private theorem malformed_lead_eq (src : Slice U8) (first : source.ByteStep)
    (e : error.LexError) (grouped : Bool) {pos : Nat}
    (read : readByte (specSource src) pos = some (specByteStep first)) :
    malformed_lead src first e grouped = ok (acceptMalformed grouped
      (Initial.malformedKind (specSource src) pos (specLexError e).kind)) := by
  obtain ⟨_, hn, rfl⟩ := file.result_of_spec (scanner.name_lead_spec first.value)
  obtain ⟨_, hs, rfl⟩ := file.result_of_spec (scanner.string_lead_spec first.value)
  obtain ⟨_, ht, rfl⟩ := file.result_of_spec (scanner.template_lead_spec first.value .Normal)
  obtain ⟨_, hd, rfl⟩ := file.result_of_spec (scanner.number_lead_spec src first)
  have branch : Initial.malformedKind (specSource src) pos (specLexError e).kind =
      if !Initial.recognizedTokenError (specSource src) pos (specLexError e).kind then none
      else if first.value.val == 35 then some .privateName
      else if Initial.nameLead first.value.val then some .name
      else if Initial.stringLead first.value.val then some .string
      else if Initial.templateLead first.value.val .normal then some .template
      else if Initial.numberLead (specSource src) (specByteStep first) then some .number
      else none := by rw [Initial.malformedKind, read]; rfl
  simp only [malformed_lead, recognized_eq e read, hn, hs, ht, hd, Std.bind_ok, specGoal,
    scanner.u8_eq_iff, UScalar.ofNatCore_val_eq, branch]
  cases Initial.recognizedTokenError (specSource src) pos (specLexError e).kind with
  | false => cases grouped <;> rfl
  | true =>
    by_cases hash : first.value.val = 35
    · cases grouped <;> simp [hash, acceptMalformed]
    have different : (first.value.val == 35) = false := by simp [hash]
    simp only [ite_eq_right hash, different, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases grouped <;> cases Initial.nameLead first.value.val <;>
      cases Initial.stringLead first.value.val <;> cases Initial.templateLead first.value.val .normal <;>
      cases Initial.numberLead (specSource src) (specByteStep first) <;> rfl

private theorem malformed_error {src : Source} {pos : Nat} {mode : Mode} {e : Diagnostic}
    (hp : pos ≤ src.length) (hs : Initial.scan src pos .normal mode = .error e) :
    Initial.malformedToken src pos mode =
      match Initial.scanLeading src pos .normal with
      | .error _ => none
      | .ok (_, start) => Initial.malformedKind src start e.kind := by
  unfold Initial.scan at hs
  rw [ite_eq_right (Nat.not_lt.mpr hp)] at hs
  unfold Initial.malformedToken
  cases hl : Initial.scanLeading src pos .normal with
  | error => rfl
  | ok pair =>
    obtain ⟨items, start⟩ := pair
    rw [hl] at hs
    dsimp only at hs ⊢
    cases hg : Initial.goalLexeme src pos start .normal mode with
    | error err => rw [hg] at hs; cases hs; rfl
    | ok token =>
      obtain ⟨_, _, _⟩ := token
      rw [hg] at hs
      contradiction

private theorem malformed_raw_spec (src : Slice U8) (pos : Usize) (e : error.LexError) (grouped : Bool)
    {mode : Mode} (hp : pos.val ≤ (specSource src).length)
    (hs : Initial.scan (specSource src) pos.val .normal mode = .error (specLexError e)) :
    malformed_raw src pos e grouped ⦃ r => r = acceptMalformed grouped
      (Initial.malformedToken (specSource src) pos.val mode) ⦄ := by
  rw [malformed_error hp hs]
  unfold malformed_raw
  step as ⟨leading, hl⟩
  simp only [Initial.scanLeading, show Goal.normal ≠ .jsxChild by decide, ↓reduceIte, ← hl]
  cases leading with
  | Err => cases grouped <;> rw [WP.spec_ok] <;> rfl
  | Ok pair =>
    obtain ⟨_, start⟩ := pair
    simp only [specLex, scanner.trivia.specLeading]
    step as ⟨byte, hb⟩
    cases byte with
    | none =>
      rw [WP.spec_ok]
      cases grouped <;> simp [Initial.malformedKind, ← hb, acceptMalformed]
    | some first =>
      simp only [malformed_lead_eq src first e grouped hb.symm, WP.spec_ok]

theorem malformed_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (pos : Usize)
    (e : error.LexError) (grouped : Bool) {m : Mode} (hm : m = specMode mode)
    (hp : pos.val ≤ (specSource src.src).length)
    (hs : Full.Read.scan src.spec pos.val .normal m = .error (specLexError e)) :
    malformed src mode pos e grouped ⦃ r => r = acceptMalformed grouped
      (Initial.malformedToken src.spec.bytes (Full.Read.probe src.spec pos.val m) m) ⦄ := by
  unfold malformed
  step with reader.probe_error_spec src pos mode hm hp hs as ⟨next, eq, bound, err⟩
  rw [← eq]
  exact malformed_raw_spec src.src next e grouped bound err

end seedbed_typescript.parser.driver.type_ahead
