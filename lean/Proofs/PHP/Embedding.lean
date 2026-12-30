import Proofs.PHP.File
import Spec.PHP.Full.Embedding
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial.parser

open Spec.PHP

theorem parse_full_derivation (src : Slice U8) :
    parse src ⦃ r => ∀ rs, r = .Ok rs → ∃ ss ts,
      Initial.decode (specRows rs) = some ss ∧
      Initial.scan (specSource src) 0 false = some ts ∧
      Full.Derives Full.grammar 185 (Full.embed ss (specSource src).length)
        (ts.filterMap Full.projectInitial) ⦄ := by
  apply WP.spec_mono (parse_spec src)
  rintro r hr rs rfl
  cases parsed : Initial.parse (specSource src) with
  | error => simp [specFile, parsed, Except.map] at hr
  | ok ss =>
    have rows : specRows rs = Initial.encode ss := by
      simpa only [specFile, parsed, Except.map, Except.ok.injEq] using hr
    obtain ⟨ts, scanned, tree⟩ := Full.embed_derives ((Initial.parse_iff _ _).mp parsed)
    exact ⟨ss, ts, Initial.decode_iff.mpr rows, scanned, tree⟩

end seedbed_php.initial.parser
