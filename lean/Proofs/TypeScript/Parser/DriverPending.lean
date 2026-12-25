import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

theorem pending_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {target : rule.Rule}
    {d : Nat} {answer : Initial.Reply Full.Node} (h : s.log.Valid) (ext : full.Extends s t)
    (eq : answer = .fail (.pending (rule.decode target))) :
    pending t s.log.live target ⦃ next u => Delivers src d (nodePost src s answer) next u ⦄ := by
  unfold pending
  apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  rw [WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, eq⟩

end seedbed_typescript.parser.driver
