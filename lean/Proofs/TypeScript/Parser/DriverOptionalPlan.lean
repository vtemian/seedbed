import Proofs.TypeScript.Parser.DriverMemberPath
import Spec.TypeScript.Full.OptionalSuffixRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional

open Spec.TypeScript

theorem pending_post {B : Type} {src : reader.Input} [src.Fresh] {s t : full.Parser} {target : rule.Rule}
    {d : Nat} {answer : Initial.Reply B} {rel : full.Parser → dispatch.Value → B → Nat → Prop}
    (h : s.log.Valid) (ext : full.Extends s t) (eq : answer = .fail (.pending (rule.decode target))) :
    pending t s.log.live target ⦃ next u => Delivers src d (relatedPost rel s answer) next u ⦄ := by
  unfold pending
  apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  rw [WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, eq⟩

structure Plan where
  src : reader.Input
  [fresh : src.Fresh]
  work : chain.Work
  ctx : Initial.Context
  s : full.Parser
  mode : ctx.mode = specMode s.mode
  context : work.q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src work.q.depth.val

attribute [instance] Plan.fresh

namespace Plan

abbrev source (p : Plan) := p.src.spec
abbrev q (p : Plan) := p.work.q
abbrev pos (p : Plan) := p.q.pos.val
abbrev read (p : Plan) := Full.Read.run (Full.incremental Full.driverRules) p.source p.q.depth.val
abbrev child (p : Plan) (pos : Usize) := { p.q with pos }
abbrev send (p : Plan) (post : Post) := Delivers p.src (p.q.depth.val + 1) post

def site (p : Plan) : Full.OptionalSite :=
  match p.work.phase with
  | .First => .first
  | .Tagged _ => .tagged
  | .Member .. => .member

theorem phase_first_eq (p : Plan) :
    (match p.work.phase with
    | .First => ok (chain.Phase.First, true)
    | .Tagged _ => ok (p.work.phase, false)
    | .Member _ _ _ => ok (p.work.phase, false)) ⦃
        v => v = (p.work.phase, decide (p.site = .first)) ⦄ := by
  unfold site
  cases p.work.phase <;> rw [WP.spec_ok] <;> rfl

theorem phase_member_eq (p : Plan) :
    (match p.work.phase with
    | .First => ok (chain.Phase.First, false)
    | .Tagged _ => ok (p.work.phase, false)
    | .Member _ _ _ => ok (p.work.phase, true)) ⦃
        v => v = (p.work.phase, decide (p.site = .member)) ⦄ := by
  unfold site
  cases p.work.phase <;> rw [WP.spec_ok] <;> rfl

structure Ready (p : Plan) (t : full.Parser) : Prop where
  ext : full.Extends p.s t
  same : t.log.entries = p.s.log.entries

structure Handles (p : Plan) (answer : Initial.Reply Full.Access) (post : Post) : Prop where
  hit : ∀ {t a v} {stop : Usize} {tr : Initial.Derivation},
    full.Extends p.s t → full.AccessRel p.source t a v →
    trace.view t.log.entries = trace.view p.s.log.entries ++ tr.observed →
    answer = .hit v stop.val tr →
    (do let k ← chain.accept p.work a stop; ok (k, t)) ⦃ k u => p.send post k u ⦄
  miss : ∀ {t}, Ready p t → answer = .fail .miss →
    chain.miss p.src t p.work ⦃ k u => p.send post k u ⦄
  pending : ∀ {t target}, full.Extends p.s t → answer = .fail (.pending (rule.decode target)) →
    driver.pending t p.work.saved target ⦃ k u => p.send post k u ⦄
  error : ∀ {t} {e : error.ParseError}, full.Extends p.s t → e ≠ .Miss →
    full.FailurePost p.s t e answer →
    post (.Err (.Parse e)) t

variable {p : Plan} {t u : full.Parser} {post : Post} {answer : Initial.Reply Full.Access}

theorem Ready.move (h : Ready p t) (more : full.Extends t u) (same : u.log.entries = t.log.entries) :
    Ready p u := ⟨h.ext.trans more, same.trans h.same⟩

theorem mode_at (p : Plan) (ext : full.Extends p.s t) : p.ctx.mode = specMode t.mode :=
  p.mode.trans (congrArg specMode ext.1.symm)

theorem ask (p : Plan) (ext : full.Extends p.s t) (k : rule.Rule) (pos : Usize)
    (hc : EntryContext p.source t (rule.decode k) (p.child pos).context p.ctx) :
    Launch p.src t (p.child pos) k (relatedPost (EntryRel p.source pos.val (rule.decode k)) t
        (p.read (rule.decode k) p.ctx pos.val)) :=
  p.children t _ k p.ctx rfl (p.mode_at ext) hc ext.2.1

theorem Handles.failed (go : p.Handles answer post) (ext : full.Extends p.s t)
    {e : error.ParseError} (ne : e ≠ .Miss) (err : full.FailurePost p.s t e answer) :
    p.send post (.Done (.Err (.Parse e))) t :=
  Delivers.done (go.error ext ne err)

theorem Handles.reject (go : p.Handles answer post) (ext : full.Extends p.s t)
    {e : error.ParseError} (ne : e ≠ .Miss) (err : full.FailurePost p.s t e answer) :
    chain.reject t p.work (.Err (.Parse e)) ⦃ k u => p.send post k u ⦄ := by
  rw [chain.reject, WP.spec_ok]
  exact go.failed ext ne err

theorem Handles.rewind (go : p.Handles answer post) (h : Ready p t) (more : full.Extends t u)
    (miss : answer = .fail .miss) :
    (do let log ← u.log.rewind t.log.live
        chain.miss p.src { u with log } p.work) ⦃ k out => p.send post k out ⦄ := by
  apply WP.spec_bind (trace.Trace.rollback_entries h.ext.2.1 more.2.1 more.2.2.2)
  rintro log ⟨ok, _, same⟩
  have grow : full.Extends t { u with log } := ⟨more.1, ok, more.2.2.1, by simp [same]⟩
  exact go.miss (h.move grow same) miss

end Plan
end seedbed_typescript.parser.driver.optional
