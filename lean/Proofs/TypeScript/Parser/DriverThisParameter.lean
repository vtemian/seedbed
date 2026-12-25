import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.ThisParameterRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.this_parameter

open Spec.TypeScript

private theorem published {src : reader.Input} [src.Fresh] {s u : full.Parser} {ctx : Initial.Context}
    {d pos : Nat} {kw : token.Token} {stop : Usize} {ty : Option Full.Node}
    {i : Option full.NodeId} {tr : Initial.Derivation} (ext : full.Extends s u)
    (h32 : U32.max < Usize.max) (lo : kw.span.start.val ≤ stop.val)
    (hi : stop.val ≤ src.spec.bytes.length)
    (target : full.resolveOptional (full.decode src.spec u.nodes.val) i = some ty)
    (trace : seedbed_typescript.trace.view u.log.entries =
      seedbed_typescript.trace.view s.log.entries ++ Full.HintReport.atom (specToken kw) ++ tr.observed) :
    publish u ⟨⟨kw.span.start, stop⟩, full.project ctx, .ThisParameter kw.span.stop i⟩
      ⦃ next out => Delivers src d (nodePost src s
        (.hit (Full.Node.thisParameter ctx (specToken kw) ty stop.val) stop.val
          ⟨specToken kw :: tr.tokens, ⟨.this_parameter, "this", pos, stop.val⟩ :: tr.marks⟩))
        next out ⦄ := by
  let node : full.Node :=
    ⟨⟨kw.span.start, stop⟩, full.project ctx, .ThisParameter kw.span.stop i⟩
  have decode : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
      node = some (Full.Node.thisParameter ctx (specToken kw) ty stop.val) := by
    rw [full.decodeNode, ite_eq_left (And.intro lo hi)]
    simp only [node, target]
    rfl
  apply WP.spec_mono (publish_spec ext.2.1 h32 decode rfl)
  rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  exact ⟨ext.trans more, _, _, _, rfl, ⟨p, rfl, built⟩, by rw [same]; simpa using trace⟩

private theorem after_annotation {src : reader.Input} [src.Fresh] {s t u : full.Parser} {ctx : Initial.Context}
    {pos d : Nat} {kw : token.Token} {r : Reply} (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank kw])
    (bounds : kw.span.start.val ≤ kw.span.stop.val ∧ kw.span.stop.val ≤ src.spec.bytes.length)
    (hp : dispatch.StagePost (dispatch.CursorValue src.spec kw.span.stop.val) t r u
      (Full.Read.run (Full.incremental Full.driverRules) src.spec d
        .annotation ctx kw.span.stop.val)) :
    resume src u (.Parameters (.ThisType ⟨s.log.live, full.project ctx, kw.span⟩)) r ⦃ next out =>
      Delivers src (d + 1) (nodePost src s
        (Full.thisParameterFinish ctx pos (specToken kw)
          (Full.Read.run (Full.incremental Full.driverRules) src.spec d
            .annotation ctx kw.span.stop.val))) next out ⦄ := by
  obtain ⟨more, reply⟩ := hp
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_parameter, finish]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_parameter, finish, WP.spec_ok]
      case Miss =>
        rw [reply.2]
        exact published (tr := {}) (i := none) (ty := none) (pos := pos) (ctx := ctx)
          (kw := kw) (stop := kw.span.stop) grow h32 bounds.1 bounds.2 rfl
          (by simp [reply.1, ht])
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, hv, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .annotation) rfl bounds.2 hit
    obtain ⟨p, read, rel⟩ := cursor.unpack_spec hv progress.1.le
    rw [rel.end_eq] at hit progress
    have means := rel.node_rel.2.2
    unfold full.Means at means
    rw [hit]
    simp only [resume, resume_parameter, finish, read, Std.bind_ok]
    exact published (tr := tr) (i := some p.node.id) (ty := some v) (pos := pos) (ctx := ctx)
      (kw := kw) (stop := p.stop) grow h32 (bounds.1.trans progress.1.le) progress.2
      (by rw [full.resolveOptional, means]; rfl) (by simp [tokens, ht])

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .this_parameter ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_this_parameter _ rfl, Full.thisParameterReply]
  unfold start
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    have bounds := reader.scanned_bounds (x := kw) hi.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwThis = .kwThis by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases hk : specTokenKind kw.kind = .kwThis
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step as ⟨saved, eq⟩
    subst saved
    step with trace.Trace.push_entries s.log kw h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    rw [WP.spec_ok]
    let child := { q with pos := kw.span.stop }
    let t := { s with log }
    have ext := full.Extends.append_log (s := s) hv ht
    apply Delivers.call (Nat.lt_succ_self _)
      (ih.cursorNode (s := t) (q := child) .Annotation rfl hm hc hv)
    intro v u post
    rw [hc]
    exact after_annotation h h32 ext ht bounds post

end seedbed_typescript.parser.driver.this_parameter
