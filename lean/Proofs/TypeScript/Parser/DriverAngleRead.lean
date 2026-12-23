import Proofs.TypeScript.Parser.DriverFailure
import Spec.TypeScript.Full.AngleRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript

def Site.result : Site → Initial.Failure → Initial.Failure
  | .«Type» => id
  | .Expression => Initial.Failure.speculate

abbrev anglePost (src : Slice U8) (s : full.Parser) (site : Site) (why : Initial.Failure) :=
  relatedPost (dispatch.DelimitedValue (specSource src)) s (.fail (site.result why))

theorem first_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (site : Site)
    (pos : Usize) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val) :
    first q pos ⦃ k => Delivers src (q.depth.val + 1)
      (anglePost src s site (Full.anglePending q.depth.val)) k s ⦄ := by
  rw [first, WP.spec_ok]
  let child := { q with pos }
  apply Delivers.forward_failure (q := child) (ctx := ctx) ih hm hc h
  change Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
    .type_argument ctx pos.val = _
  rw [Full.anglePending_run rfl]
  cases site
  · rfl
  · exact congrArg Initial.Reply.fail Full.anglePending_speculate.symm

theorem error_spec (src : Slice U8) (s : full.Parser) (site : Site) (d : Nat)
    (e : error.LexError) (h : s.log.Valid) :
    diagnostic site e ⦃ k => Delivers src d (anglePost src s site (.lexical (specLexError e))) k s ⦄ := by
  cases site <;> simp only [diagnostic, failed, WP.spec_ok] <;> apply Delivers.done
  · exact ⟨.refl h, rfl⟩
  · exact ⟨.refl h, rfl, rfl⟩

end seedbed_typescript.parser.driver.angle
