import Proofs.TypeScript.Parser.DriverDeclarationPart
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration

open Spec.TypeScript

variable {src : reader.Input} {head : Head} {s : full.Parser} {post : Post} {ctx : Initial.Context}

abbrev read (src : reader.Input) (head : Head) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val

abbrev work (src : reader.Input) (head : Head) (ctx : Initial.Context) :=
  Full.declarationWork src.spec (read src head) ctx head.q.pos.val head.style.spec

def Complete (src : reader.Input) (s : full.Parser) (head : Head) (post : Post)
    (answer : Initial.Reply Full.Node) : Prop :=
  ∀ r t, nodePost src s answer r t →
    finish t head r ⦃ next u => Delivers src (head.q.depth.val + 1) post next u ⦄

private theorem attempt_spec (hm : ctx.mode = specMode s.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid)
    (ih : Children src head.q.depth.val) (p : Part) (ps : List Part)
    (linked : Linked (p :: ps))
    (endStep : Complete src s head post (Full.DeclarationPart.steps (read src head) ctx
      head.q.pos.val head.style.spec ((p :: ps).map Part.spec))) :
    (do let k ← attempt head p; ok (k, s))
      ⦃ next u => Delivers src (head.q.depth.val + 1) post next u ⦄ := by
  induction ps generalizing p s
  all_goals
    rw [List.map_cons, Full.DeclarationPart.steps] at endStep
    let childCtx := p.spec.scope head.style.spec ctx
    let q := { head.q with context := full.project childCtx }
    have mode : childCtx.mode = specMode s.mode := by cases p <;> exact hm
    simp only [attempt, target_eq, hc, scope_eq, Std.bind_ok, WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _)
      (ih s q (.Node p.rule) childCtx rfl mode (by cases p <;> rfl) h)
    intro r t answer
    have result := (post_node p.rule (by cases p <;> rfl)).mp answer
    rw [child_eq] at result
    rw [driver.resume, resume_statement]
    by_cases miss : r = .Err (.Parse .Miss)
    case neg =>
      rw [resume_keep _ _ _ _ miss]
      exact endStep r t (result.keep miss _)
    subst r
    obtain ⟨ext, same, absent⟩ := result
    erw [absent, Initial.choiceReply] at endStep
    obtain ⟨jump, rest⟩ := linked
    simp only [resume, jump, Std.bind_ok]
    erw [Std.bind_ok]
    first
      | exact endStep (.Err (.Parse .Miss)) t ⟨ext, same, rfl⟩
      | rename_i a ps recur
        apply recur (s := t) (p := a) (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 rest
        intro r u child
        exact endStep r u (dispatch.StagePost.retry ext same child)

theorem worker_spec [src.Fresh] (hm : ctx.mode = specMode s.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid)
    (ih : Children src head.q.depth.val)
    (endStep : Complete src s head post (work src head ctx)) :
    worker src s head ⦃ next u => Delivers src (head.q.depth.val + 1) post next u ⦄ := by
  obtain ⟨answer, eq, seen⟩ := file.result_of_spec (reader.scan_doc_spec src head.q.pos .Normal s.mode)
  simp only [specGoal, ← hm] at seen
  rw [worker, eq, Std.bind_ok]
  unfold work Full.declarationWork at endStep
  rw [← seen] at endStep
  cases answer with
  | Err err => exact endStep _ s ⟨.refl h, rfl⟩
  | Ok word =>
    simp only [specScan, route_eq, show (specToken word).kind = specTokenKind word.kind by rfl]
      at endStep
    simp only [first_eq, Std.bind_ok]
    exact attempt_spec hm hc h ih _ _ (route_linked _) endStep

end seedbed_typescript.parser.driver.declaration
