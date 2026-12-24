import Proofs.TypeScript.Lexical.WordLookup
import Proofs.TypeScript.Lexical.Name
import Proofs.TypeScript.Lexical.Predicates
import Spec.TypeScript.Lexical.NameToken
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

def specFlagged (x : token.TokenKind × Usize × token.TokenFlags) : TokenKind × Nat × TokenFlags :=
  (specTokenKind x.1, x.2.1.val, specFlags x.2.2)

theorem name_kind_spec (id : name.IdentifierName) (hash jsx : Bool) (n : IdentifierName)
    (he : name.specName id = name.summary n) :
    name_kind id hash jsx ⦃ r => specTokenKind r = Initial.nameKind n hash jsx ⦄ := by
  unfold name_kind Initial.nameKind
  cases hash
  · have hk : id.info.key.val = n.info.key :=
      congrArg (fun s : name.Summary => s.2.key) he
    simp only [Bool.false_eq_true, ite_false]
    step as ⟨pair, hp⟩
    rw [hk, n.lookup_info] at hp
    cases hw : lookupWord n.value with
    | none => cases pair <;> simp [hw, specTokenKind] at hp ⊢
    | some w =>
      cases pair with
      | none => simp [hw] at hp
      | some pair =>
        obtain ⟨kind, category⟩ := pair
        rw [hw, Option.map_some, Option.map_some] at hp
        have h : specTokenKind kind = w.kind := congrArg Prod.fst (Option.some.inj hp)
        simp [h]
  · cases jsx <;> simp [specTokenKind]

@[step]
theorem name_miss_spec (src : Slice U8) (pos : Usize) (first : source.ByteStep) :
    name_miss src pos first ⦃ r => specLexError r =
      Initial.nameMiss (specSource src) pos.val (specByteStep first) ⦄ := by
  unfold name_miss Initial.nameMiss
  simp only [u8_eq_iff, specByteStep]
  split
  next h =>
    step as ⟨suffix, hs⟩
    erw [← hs]
    cases suffix <;> simp [h, specLexError]
  next h =>
    change first.value.val ≠ 239 at h
    simp [h, specLexError]

@[step]
theorem name_lexeme_spec (src : Slice U8) (pos : Usize) (first : source.ByteStep) (jsx : Bool) :
    name_lexeme src pos first jsx ⦃ r => specLex specFlagged r =
      Initial.nameLexeme (specSource src) pos.val (specByteStep first) jsx ⦄ := by
  unfold name_lexeme Initial.nameLexeme
  let hash := decide (first.value = 35#u8)
  let start := if hash then first.next else pos
  have hh : (first.value.val == 35) = hash := by
    apply Bool.eq_iff_iff.mpr
    simp [hash, u8_eq_iff]
  have hs : (if hash then first.next.val else pos.val) = start.val := by
    unfold start
    split <;> rfl
  simp only [specByteStep, hh, hs]
  apply WP.spec_bind (Pₘ := fun s => s = start)
  · unfold start hash
    simp
    split <;> simp
  rintro _ rfl
  step with name.read_name_spec src start jsx as ⟨entry, he⟩
  cases hn : readName (specSource src) start.val jsx with
  | error d =>
    rw [hn] at he
    cases entry <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map] at he ⊢
    exact he
  | ok opt =>
    rw [hn] at he
    cases entry with
    | Err => simp [specLex, Except.map] at he
    | Ok out =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases out <;> cases opt <;> simp [specLex, Except.map] at he ⊢
      · step as ⟨err, herr⟩
        exact congrArg Except.error herr
      rename_i actual n
      step with name_kind_spec actual _ jsx n he as ⟨kind, hk⟩
      have hstop : actual.span.stop.val = n.span.stop :=
        congrArg (fun s : name.Summary => s.1.stop) he
      have hf : actual.info.fixed = n.fixed := congrArg (fun s : name.Summary => s.2.fixed) he
      have hb : actual.info.braced = n.braced := congrArg (fun s : name.Summary => s.2.braced) he
      simp [specFlagged, specFlags, hk, hstop, hf, hb, hash]

end seedbed_typescript.scanner
