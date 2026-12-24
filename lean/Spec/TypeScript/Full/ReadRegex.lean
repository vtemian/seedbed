import Spec.TypeScript.Full.ReadRun
import Spec.TypeScript.Lexical.RegexGoal

namespace Spec.TypeScript.Initial.Doc

theorem Reader.scan_regex_miss {d : Reader} {src : Source} {pos : Nat} {t : Token}
    (hs : d.scan src pos .normal = .ok t)
    (h1 : t.kind ≠ .slash) (h2 : t.kind ≠ .slashAssign) :
    ∃ u, d.scan src pos .regex = .ok u ∧ u.kind ≠ .regex := by
  let pre := d.star src pos
  let cursor := shifted pos pre
  change (match finish pre (Initial.scan src cursor .normal d.mode) with
    | .error e => ScanResult.error e
    | .ok p => .ok p.logical) = .ok t at hs
  cases hn : Initial.scan src cursor .normal d.mode with
  | error => rw [hn] at hs; cases hs
  | ok raw =>
    rw [hn] at hs
    cases hs
    let x := Packet.mk pre raw
    have same := x.observable.1
    obtain ⟨other, hit, ne⟩ := Initial.scan_regex_miss hn
      (fun he => h1 (same.trans he)) (fun he => h2 (same.trans he))
    let y := Packet.mk pre other
    refine ⟨y.logical, ?_, fun he => ne (y.observable.1.symm.trans he)⟩
    change (match finish pre (Initial.scan src cursor .regex d.mode) with
      | .error e => ScanResult.error e
      | .ok p => .ok p.logical) = .ok y.logical
    rw [hit]
    rfl

end Spec.TypeScript.Initial.Doc
