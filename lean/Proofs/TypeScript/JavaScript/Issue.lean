import Proofs.TypeScript.Parser.FullCheckSource
import Spec.TypeScript.JavaScript.ModuleSyntax
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript

open Spec.TypeScript check_stack

abbrev BestRel := WinnerFor JavaScript.checkAlternatives

theorem shared_winner {x : Option Issue} {i : Full.Best} (h : Winner x i) : BestRel x i := by
  cases h with
  | none => exact .none
  | some hit => exact .some ⟨hit.priority, hit.span, JavaScript.shared_key hit.key⟩

theorem module_winner (r : JavaScript.ModuleSyntax.Restriction) (span : text.Span) (p : Usize)
    (priority : p.val = (r.issue (specSpan span)).priority) :
    BestRel (some ⟨p, span⟩) (some (r.issue (specSpan span))) := by
  refine .some ⟨priority, ?_, ?_⟩
  · cases r <;> rfl
  · change JavaScript.checkAlternatives[p.val]? = _
    rw [priority]
    exact r.key (specSpan span)

theorem module_walk {ops : Operations} {p : Projection} {loop : Loop} {limit : Usize}
    {n : Full.Node} {keep : alloc.vec.Vec Siblings → Prop}
    (unroll : Unroll ops limit loop)
    (sound : Sound ops p JavaScript.ModuleSyntax.step keep JavaScript.checkAlternatives)
    (fresh : keep (alloc.vec.Vec.new Siblings)) (root : p.node .Source n) :
    start loop ⦃ r => PostFor JavaScript.checkAlternatives limit.val (n.visits [])
      (JavaScript.ModuleSyntax.check n) r ⦄ := by
  rw [← JavaScript.ModuleSyntax.cursor]
  exact walk_for_spec unroll sound fresh root

end seedbed_typescript.parser.full.javascript
