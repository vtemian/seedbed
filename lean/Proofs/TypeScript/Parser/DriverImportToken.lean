import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.DriverCut
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ReadExportNamespaceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_token

open Spec.TypeScript

def Rel (src : Source) (pos : Nat) (_ : full.Parser) (span : text.Span) (t : Token)
    (q : Nat) : Prop :=
  t.span = specSpan span ∧ q = span.stop.val ∧ span.start.val ≤ span.stop.val ∧
    pos ≤ span.stop.val ∧ span.stop.val ≤ src.length

def Mode.Valid (ctx : Initial.Context) : Mode → Prop
  | .Word context | .RequiredWord context => context = full.project ctx
  | _ => True

def Mode.read (src : Full.Read.Input) (ctx : Initial.Context) (pos : Nat) (k : TokenKind) :
    Mode → Initial.Reply Spec.TypeScript.Token
  | .Word _ => Full.importWord src ctx pos k
  | .RequiredWord _ => Full.Read.exportKeywordReply src ctx pos k true
  | .Token => Full.importToken src ctx pos k
  | .Required => Full.typeCloseRequired src ctx pos k

theorem take_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (pos : Usize)
    (kind : token.TokenKind) (m : Mode) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (valid : m.Valid ctx) :
    take src s pos kind m ⦃ r out => full.Post (Rel src.spec pos.val) s r out
      (m.read src.spec ctx pos.val (specTokenKind kind)) ⦄ := by
  unfold take
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  cases item with
  | Err =>
    erw [WP.spec_ok]
    cases m <;> simp only [Mode.read, Full.importToken, Full.importWord, Full.Read.exportKeywordReply,
        Full.typeCloseRequired,
      ← hi, specScan] <;> exact ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := (reader.scan_valid (t := specToken x) hi.symm).1.1.bounds
    have start := (reader.scanned_bounds (x := x) hi.symm).1
    simp only [kind_ne, Std.bind_ok, show specTokenKind x.kind = (specToken x).kind by rfl]
    by_cases hk : (specToken x).kind = specTokenKind kind
    case neg =>
      cases m <;> simp only [Mode.read, Full.importToken, Full.importWord, Full.Read.exportKeywordReply,
        Full.typeCloseRequired,
        ← hi, specScan, ite_eq_right hk, ↓reduceIte, WP.spec_ok]
      all_goals first | exact ⟨.refl h, rfl⟩ | exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    have same : ∀ b, escaped m x.flags = ok b →
        m.read src.spec ctx pos.val (specTokenKind kind) =
          if b then .fail (.syntaxError x.span.start.val)
          else .hit (specToken x) x.span.stop.val {tokens := [specToken x]} := by
      intro b he
      cases m with
      | Word context | RequiredWord context =>
        change context = _ at valid
        subst context
        rw [escaped, type_word.invalid_escape_eq] at he
        simp only [Result.ok.injEq] at he
        subst b
        simp only [Mode.read, Full.importWord, Full.Read.exportKeywordReply, ← hi, specScan, ite_eq_left hk]
        rfl
      | Token | Required =>
        rw [escaped] at he
        simp only [Result.ok.injEq] at he
        subst b
        simp only [Mode.read, Full.importToken, Full.typeCloseRequired,
          ← hi, specScan, ite_eq_left hk]
        rfl
    have existsFlag : ∃ b, escaped m x.flags = ok b := by
      cases m with
      | Word context | RequiredWord context =>
        change context = _ at valid
        subst context
        exact ⟨_, type_word.invalid_escape_eq ctx x⟩
      | Token | Required => exact ⟨false, rfl⟩
    obtain ⟨b, hb⟩ := existsFlag
    rw [hb, Std.bind_ok, same b hb]
    cases b with
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      refine ⟨full.Extends.append_log hv ht, _, _, _, rfl, ⟨rfl, rfl, start, bounds⟩, ?_⟩
      simp [ht]

end seedbed_typescript.parser.driver.import_token
