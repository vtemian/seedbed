import Proofs.TypeScript.Lexical.NameInfo
import Proofs.TypeScript.Lexical.Spelling
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.name

open Spec.TypeScript

abbrev Summary := Span × Spec.TypeScript.NameInfo

def specName (n : IdentifierName) : Summary := (specSpan n.span, specInfo n.info)

def summary (n : Spec.TypeScript.IdentifierName) : Summary := (n.span, n.info)

private def finishRun (start : Nat) (info : Spec.TypeScript.NameInfo) :
    Except Diagnostic Spec.TypeScript.IdentifierName → Except Diagnostic (Option Summary)
  | .error d => .error d
  | .ok n => .ok (some (⟨start, n.span.stop⟩, n.units.foldl NameInfo.add info))

@[step]
theorem continuation_spec (src : Slice U8) (pos : Usize) (jsx : Bool) :
    continuation src pos jsx ⦃ r => specLex (Option.map identifier.specUnit) r =
      identifierContinuation (specSource src) pos.val jsx ⦄ := by
  unfold continuation identifierContinuation
  cases jsx with
  | false => simpa using identifier.scan_identifier_part_spec src pos
  | true =>
    simp only [ite_true]
    step as ⟨hit, hh⟩
    rw [← hh]
    cases hit with
    | none => exact identifier.scan_identifier_part_spec src pos
    | some next => simp [identifier.specUnit, specLex]

private theorem read_name_loop_spec (src : Slice U8) (start : Usize) (jsx : Bool)
    (unit : identifier.IdentifierUnit) (info : NameInfo) (pos : Nat)
    (hb : pos < unit.next.val ∧ unit.next.val ≤ (specSource src).length) :
    read_name_loop src start jsx unit info ⦃ r => specLex (Option.map specName) r =
      finishRun start.val (specInfo info)
        (nameRun (specSource src) jsx pos (identifier.specUnit unit)) ⦄ := by
  rw [read_name_loop, nameRun, show (identifier.specUnit unit).next = unit.next.val from rfl, dite_eq_left hb]
  step as ⟨acc, ha⟩
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, finishRun]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases opt with
    | none => simp [specName, specSpan, specLex, finishRun, ha]
    | some next =>
      have hp := identifierContinuation_progress he.symm
      refine WP.spec_mono (read_name_loop_spec src start jsx next acc unit.next.val hp) ?_
      intro r hr
      rw [hr, ha]
      simp only [specLex, Option.map_some]
      cases nameRun (specSource src) jsx unit.next.val (identifier.specUnit next) <;> rfl
termination_by (specSource src).length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hb.1 hb.2) hb.1

theorem read_name_spec (src : Slice U8) (pos : Usize) (jsx : Bool) :
    read_name src pos jsx ⦃ r => specLex (Option.map specName) r =
      (readName (specSource src) pos.val jsx).map (Option.map summary) ⦄ := by
  unfold read_name readName
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases opt with
    | none => simp [specLex, Except.map]
    | some first =>
      have hp := identifierUnit_progress he.symm
      refine WP.spec_mono (read_name_loop_spec src pos jsx first ⟨1#u64, false, false⟩ pos.val hp) ?_
      intro r hr
      rw [hr]
      simp only [specLex, Option.map_some]
      cases h : nameRun (specSource src) jsx pos.val (identifier.specUnit first) with
      | error => rfl
      | ok n =>
        have hs := (nameRun_valid h).1
        change Except.ok (some (Span.mk pos.val n.span.stop,
          n.units.foldl Spec.TypeScript.NameInfo.add .start)) = Except.ok (some (summary n))
        rw [n.fold_info, ← hs]
        rfl

def NamePost (src : Source) (r : core.result.Result (Option IdentifierName) error.LexError)
    (expected : NameResult) : Prop :=
  specLex (Option.map specName) r = expected.map (Option.map summary) ∧
  ∀ actual n, r = .Ok (some actual) → expected = .ok (some n) →
    Spells src actual.span.start.val actual.span.stop.val n.units

private theorem namePost {src : Source} {r : core.result.Result (Option IdentifierName) error.LexError}
    {expected : NameResult} (h : specLex (Option.map specName) r = expected.map (Option.map summary))
    (hs : ∀ {n}, expected = .ok (some n) → Spells src n.span.start n.span.stop n.units) :
    NamePost src r expected := by
  refine ⟨h, ?_⟩
  rintro actual n rfl he
  rw [he] at h
  have heq : specName actual = summary n := Option.some.inj (Except.ok.inj h)
  have heq' : specSpan actual.span = n.span := congrArg Prod.fst heq
  have hw := hs he
  rw [← heq'] at hw
  exact hw

theorem scan_identifier_name_spec (src : Slice U8) (pos : Usize) :
    scan_identifier_name src pos ⦃ r =>
      NamePost (specSource src) r (identifierName (specSource src) pos.val) ⦄ := by
  apply WP.spec_mono (read_name_spec src pos false)
  exact fun _ h => namePost h readName_spells

theorem scan_jsx_identifier_spec (src : Slice U8) (pos : Usize) :
    scan_jsx_identifier src pos ⦃ r =>
      NamePost (specSource src) r (jsxIdentifierName (specSource src) pos.val) ⦄ := by
  apply WP.spec_mono (read_name_spec src pos true)
  exact fun _ h => namePost h readName_spells

theorem scan_private_identifier_spec (src : Slice U8) (pos : Usize) :
    scan_private_identifier src pos ⦃ r =>
      NamePost (specSource src) r (privateIdentifier (specSource src) pos.val) ⦄ := by
  unfold scan_private_identifier
  refine WP.spec_mono (P₀ := fun r => specLex (Option.map specName) r =
    (privateIdentifier (specSource src) pos.val).map (Option.map summary)) ?_
    (fun _ h => namePost h privateIdentifier_spells)
  unfold privateIdentifier
  step as ⟨hash, hh⟩
  rw [← hh]
  cases hash with
  | none => simp [specLex, Except.map]
  | some start =>
    unfold scan_identifier_name
    refine WP.spec_bind (read_name_spec src start false) ?_
    intro entry he
    simp only [Option.map_some, identifierName]
    cases hn : readName (specSource src) start.val false with
    | error d =>
      cases entry <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, hn, Except.map] at he ⊢
      exact he
    | ok opt =>
      cases entry with
      | Err => simp [specLex, hn, Except.map] at he
      | Ok out =>
        cases opt <;> cases out <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          specLex, specLexError, hn, Except.map, summary, specName,
          Spec.TypeScript.IdentifierName.private_info] at he ⊢
        simp [specInfo, specSpan] at he ⊢
        simp [Spec.TypeScript.IdentifierName.prepend, ← he.1, ← he.2]

end seedbed_typescript.scanner.name
