import Proofs.TypeScript.Lexical.WordLookup
import Proofs.TypeScript.Lexical.Name
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.keyword

open Spec.TypeScript

def WordPost (src : Source) (r : core.result.Result (Option WordHit) error.LexError)
    (expected : WordResult) : Prop :=
  match r, expected with
  | .Err e, .error d => specLexError e = d
  | .Ok none, .ok none => True
  | .Ok (some actual), .ok (some hit) =>
    name.specName actual.identifier = name.summary hit.identifier ∧
    specPair (actual.kind, actual.category) = wordPair hit.word ∧
    Spells src actual.identifier.span.start.val actual.identifier.span.stop.val hit.identifier.units
  | _, _ => False

theorem read_word_spec (src : Slice U8) (pos : Usize) (contextual : Bool) :
    read_word src pos contextual ⦃ r =>
      WordPost (specSource src) r (readWord (specSource src) pos.val contextual) ⦄ := by
  unfold read_word readWord
  step with name.scan_identifier_name_spec src pos as ⟨entry, h⟩
  obtain ⟨he, hs⟩ := h
  cases hn : identifierName (specSource src) pos.val with
  | error d =>
    cases entry <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      hn, specLex, Except.map, WordPost] at he ⊢
    exact he
  | ok opt =>
    cases entry with
    | Err => simp [hn, specLex, Except.map] at he
    | Ok out =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases out <;> cases opt <;> simp [hn, specLex, Except.map, WordPost] at he ⊢
      rename_i actual n
      have spell := hs actual n rfl hn
      have hk : actual.info.key.val = n.info.key :=
        congrArg (fun s : name.Summary => s.2.key) he
      step as ⟨pair, hp⟩
      rw [hk, n.lookup_info] at hp
      cases hw : lookupWord n.value with
      | none => cases pair <;> simp [hw] at hp ⊢
      | some w =>
        cases pair with
        | none => simp [hw] at hp
        | some pair =>
          obtain ⟨kind, category⟩ := pair
          rw [hw, Option.map_some, Option.map_some] at hp
          have hpair := Option.some.inj hp
          have hc : specClass category = w.category := congrArg Prod.snd hpair
          cases category <;> cases contextual <;> simp [← hc, specClass, he, hpair, spell]

theorem scan_keyword_spec (src : Slice U8) (pos : Usize) :
    scan_keyword src pos ⦃ r =>
      WordPost (specSource src) r (Spec.TypeScript.keyword (specSource src) pos.val) ⦄ :=
  read_word_spec src pos false

theorem scan_contextual_word_spec (src : Slice U8) (pos : Usize) :
    scan_contextual_word src pos ⦃ r =>
      WordPost (specSource src) r (contextualWord (specSource src) pos.val) ⦄ :=
  read_word_spec src pos true

end seedbed_typescript.scanner.keyword
