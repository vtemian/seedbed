import Proofs.TypeScript.Check.Attributes
import Proofs.TypeScript.Tree.Walk
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript seedbed_typescript.parser tree.walk

def CheckResult (v : Option Initial.Violation) : core.result.Result Unit CheckError → Prop
  | .Ok _ => v = none
  | .Err (.DuplicateJsxAttribute p) => v = some (.duplicateJsxAttribute p.val)
  | .Err .InvalidTree | .Err .InvalidSpan => False

private theorem loop_spec (src : Slice U8) (a : tree.Arena) (w : Walk)
    (best : Option Usize) (es : List Initial.Event) (hw : Walk.Ready (specSource src) a w es) :
    check_loop a src w best ⦃ r => CheckResult
      ((Initial.earlier (best.map (·.val)) (Initial.checkNodes (specSource src)
        (es.filterMap Initial.Event.entered))).map Initial.Violation.duplicateJsxAttribute) r ⦄ := by
  induction es generalizing w best with
  | nil =>
    unfold check_loop
    step with Walk.walk_next_spec hw as ⟨r, out, hs⟩
    obtain ⟨rfl, _⟩ := hs
    cases best <;> simp [CheckResult, Initial.checkNodes, Initial.earlier]
  | cons e es ih =>
    unfold check_loop
    step with Walk.walk_next_spec hw as ⟨r, out, hs⟩
    cases e with
    | leave n =>
      obtain ⟨j, rfl, _, ho⟩ := hs
      exact ih out best ho
    | enter n =>
      obtain ⟨j, rfl, hm, ho⟩ := hs
      step with check_duplicate_jsx_attribute_spec src hm as ⟨r, candidate, hr, hc⟩
      simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with earlier_spec best candidate as ⟨nextBest, hn⟩
      apply WP.spec_mono (ih out nextBest ho)
      intro r he
      rw [hn, hc, Initial.earlier_assoc] at he
      simpa only [List.filterMap_cons, Initial.Event.entered, Initial.checkNodes, List.foldr_cons,
        Initial.checkNode_eq] using he

theorem check_correct (src : Slice U8) (file : tree.Tree) {v : Initial.Node}
    (h : Means (specSource src) file.arena file.root v) :
    check src file ⦃ r => CheckResult (Initial.check (specSource src) v) r ⦄ := by
  unfold check
  step with Walk.walk_from_root_spec h as ⟨w, hw⟩
  apply WP.spec_mono (loop_spec src file.arena w none v.events hw)
  intro r hr
  rw [Initial.Node.events_preorder] at hr
  exact hr

end seedbed_typescript.check
