import Proofs.TypeScript.JavaScript.Driver
import Spec.TypeScript.JavaScript.AnnotationExamples
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript

open Spec.TypeScript

theorem javascript_typed_miss_spec (src : Slice U8) (s : Parser) (q : Request) (k : rule.Rule)
    (goal : SourceType) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : driver.EntryContext (specSource src) s (rule.decode k) q.context ctx)
    (typed : JavaScript.typedOnly (rule.decode k) = true) (d : Nat) (depth : q.depth.val = d + 1)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k goal ⦃ r out =>
      dispatch.CompletePost (driver.EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
        (.fail .miss) ⦄ := by
  apply WP.spec_mono (javascript_probe_spec src s q k goal ctx hm hc h h32)
  rintro ⟨r, out⟩ post
  rw [depth, Initial.run, JavaScript.typed_miss _ _ _ _ _ _ typed] at post
  exact post

theorem javascript_binding_error_spec (src : Slice U8) (s : Parser) (q : Request) (goal : SourceType)
    (bytes : specSource src = JavaScript.Annotation.binding) (pos : q.pos.val = 0)
    (depth : q.depth.val = 128) (hc : q.context = project (.root (specMode s.mode)))
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q (.Items .File) goal ⦃ r out =>
      (∃ p : Usize, r = .Err (.Parse (.SyntaxError p)) ∧ p.val = 11) ∨
      (r = .Err (.Parse .TooLarge) ∧
        (U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length)) ⦄ := by
  apply WP.spec_mono (javascript_probe_spec src s q (.Items .File) goal
    (.root (specMode s.mode)) rfl hc h h32)
  rintro ⟨r, out⟩ post
  rw [bytes, pos, depth, show rule.decode (.Items .File) = .file by rfl,
    JavaScript.Annotation.binding_error] at post
  obtain ⟨result, rfl, _, facts⟩ := post
  cases result with
  | Ok x =>
    obtain ⟨_, _, _, hit, _⟩ := facts
    cases hit
  | Err err =>
    cases err
    case TooLarge => exact .inr ⟨rfl, facts⟩
    case SyntaxError p =>
      exact .inl ⟨p, rfl, (Initial.Failure.syntaxError.inj (Initial.Reply.fail.inj facts)).symm⟩
    case Miss => cases facts.2
    all_goals cases facts

end seedbed_typescript.parser.full.javascript
