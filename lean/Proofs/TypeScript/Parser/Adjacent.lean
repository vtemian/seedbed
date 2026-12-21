import Proofs.TypeScript.Lexical.Resume
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Lexical.Adjacent
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript

theorem trace_adjacent (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (t : tree.Tree) (hp : parse src mode = ok (.Ok t)) (pre rest : List token.Token)
    (a b : token.Token) (ht : t.log.tokens = pre ++ a :: b :: rest) :
    a.kind ≠ .Eof ∧ scanner.scan src a.span.stop b.goal mode = ok (.Ok b) ∧
      (b.goal = .JsxChild → b.span.start = a.span.stop ∧ b.leading.val = []) := by
  have h := parse_spec src mode h32
  rw [hp, WP.spec_ok] at h
  obtain ⟨_, tr, he, _, _, hm⟩ := h
  have hr := (Initial.parse_trace he).2.2
  rw [ht, List.map_append, List.map_cons, List.map_cons] at hm
  rw [← hm] at hr
  obtain ⟨hn, hs⟩ := Initial.replay_adjacent hr
  have hb : scanner.scan src a.span.stop b.goal mode = ok (.Ok b) := by
    obtain ⟨result, herr, hspec⟩ := result_of_spec (scanner.scan_correct src a.span.stop b.goal mode)
    have eq : specScan result = .ok (specToken b) := hspec.trans hs
    cases result with
    | Err => cases eq
    | Ok value =>
      have hv : value = b := specToken_injective (ScanResult.ok.inj eq)
      rwa [hv] at herr
  refine ⟨fun ha => hn (by simp [specToken, ha, specTokenKind]), hb, ?_⟩
  intro hg
  rw [hg] at hb
  have hr := scanner.scan_jsx_resume src a.span.stop mode
  rw [hb, WP.spec_ok] at hr
  exact hr b rfl

end seedbed_typescript.parser.file
