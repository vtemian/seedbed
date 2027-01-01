import Proofs.TypeScript.Parser.DriverChainMember
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

namespace Trail

variable {l : Loop} {d : Trial l}

private theorem done (z : Trail d) (fuel : Nat)
    (eq : l.step = Initial.prependReply z.tr
      (Full.bangsFrom l.p.source l.p.ctx l.p.read z.xs z.pos.val (fuel + 1)))
    (miss : Full.optionalBang l.p.source l.p.ctx z.pos.val = .fail .miss) :
    (do let k ← optional.call z.plan.work
        ok (k, z.u.log)) ⦃ k log => l.sends k { z.u with log } ⦄ := by
  rw [Full.bangsFrom_stop miss] at eq
  apply WP.spec_bind (z.member_spec eq)
  intro k out
  rw [WP.spec_ok]
  exact out

theorem bangs_spec (z : Trail d) (fuel : Nat)
    (room : l.p.source.length - z.pos.val < fuel)
    (eq : l.step = Initial.prependReply z.tr
      (Full.bangsFrom l.p.source l.p.ctx l.p.read z.xs z.pos.val fuel)) :
    member_loop z.u.mode l.p.src.src l.p.src.entry l.p.src.ahead l.p.src.javascript
      z.u.log (l.p.q z.pos) l.p.s.log.live l.c d.start.log.live z.bangs
      ⦃ k log => l.sends k { z.u with log } ⦄ := by
  induction fuel generalizing z with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    have ext := l.ready.ext.trans (d.ext.trans z.grow)
    have mode := l.p.mode.trans (congrArg specMode ext.1.symm)
    rw [member_loop]
    apply WP.spec_bind (reader.scan_doc_spec l.p.src z.pos .Normal z.u.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    change specScan item = Initial.Doc.Reader.scan ⟨l.p.ctx.mode, l.p.source.entry⟩ l.p.source.bytes z.pos.val .normal at hs
    cases item with
    | Err e =>
      have bad : l.step = .fail (.lexical (specLexError e)) := by
        rw [eq, Full.bangsFrom, Initial.gather, Full.optionalBang, ← hs]
        rfl
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, l.failure (by intro bad; cases bad) bad⟩
    | Ok x =>
      have scan : Initial.Doc.Reader.scan ⟨l.p.ctx.mode, l.p.source.entry⟩ l.p.source.bytes z.pos.val .normal = .ok (specToken x) := hs.symm
      have kind : (specToken x).kind = specTokenKind x.kind := rfl
      simp only [kind_ne, yield_expression.preceding_line_break_eq, Std.bind_ok,
        show specTokenKind .Bang = .bang by rfl]
      by_cases hk : specTokenKind x.kind = .bang
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte]
        exact z.done fuel eq (by simp [Full.optionalBang, scan, kind, hk])
      cases line : (specToken x).precedingLineBreak
      case true =>
        simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
        exact z.done fuel eq (by simp [Full.optionalBang, scan, line])
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      have hit : Full.optionalBang l.p.source l.p.ctx z.pos.val =
          .hit ⟨.nonNull, x.span.stop.val⟩ x.span.stop.val
            ⟨[specToken x], [⟨.optional_chain, "non_null", z.pos.val, x.span.stop.val⟩]⟩ := by
        simp [Full.optionalBang, scan, kind, hk, line]
        rfl
      have progress : z.pos.val < x.span.stop.val ∧ x.span.stop.val ≤ l.p.source.length :=
        reader.scan_progress scan (by rw [kind, hk]; decide)
      step with trace.Trace.push_entries z.u.log x z.grow.2.1 as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, large⟩ | ⟨rfl, valid, _, tokens⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨ext, Or.inr (large ▸
          (show z.u.log.live.val ≤ z.u.log.slots.val.length from z.grow.2.1))⟩
      have space : z.bangs.val.length < Usize.max := by
        have lo := Nat.le_trans (Nat.le_add_left _ _) z.parts.bounds
        rw [List.length_map] at lo
        have hi : x.span.stop.val ≤ Usize.max := by scalar_tac
        exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt lo progress.1) hi
      step with alloc.vec.Vec.push_spec z.bangs x.span.stop space as ⟨bangs, hb⟩
      have grow := full.Extends.append_log (s := z.u) valid tokens
      let tr : Initial.Derivation :=
        ⟨[specToken x], [⟨.optional_chain, "non_null", z.pos.val, x.span.stop.val⟩]⟩
      let y : Trail d := ⟨{ z.u with log }, x.span.stop, bangs,
        z.xs ++ [⟨.nonNull, x.span.stop.val⟩], z.tr.append tr, z.grow.trans grow,
        by
          rw [hb, List.map_append, List.map_singleton]
          exact (z.parts.grow grow.2.2.1).append (.cons ⟨rfl, rfl, progress.2⟩ progress.1 .nil),
        progress.2, by simp [tokens, z.seen, tr]⟩
      apply ih y (Full.access_remaining (src := l.p.source.bytes) room progress.1 progress.2)
      rw [eq, Full.bangsFrom_next hit progress.1, Full.prependReply_append]

end Trail

theorem Loop.after_tag_miss (l : Loop) {u : full.Parser} (more : full.Extends l.t u)
    (same : u.log.entries = l.t.log.entries)
    (miss : Full.optionalAction l.p.source l.p.ctx l.p.read l.c.stop.val .tagged = .fail .miss) :
    member l.p.src u (l.p.q l.c.stop) l.p.s.log.live l.c ⦃ k out => l.sends k out ⦄ := by
  let d : Trial l := ⟨u, more, same⟩
  let z : Trail d := ⟨u, l.c.stop, alloc.vec.Vec.new _, [], {}, .refl more.2.1, .nil,
    l.ready.bound, by simp [same]⟩
  simp only [member, trace.Trace.checkpoint, Std.bind_ok]
  have eq : l.step = Initial.prependReply z.tr (Full.bangsFrom l.p.source l.p.ctx l.p.read
      z.xs z.pos.val (l.p.source.length - z.pos.val + 1)) := by
    rw [step, Full.optionalContinuation, miss, Full.optionalBangs_start]
    rfl
  apply WP.spec_bind (z.bangs_spec _ (Nat.lt_succ_self _) eq)
  rintro ⟨k, log⟩ out
  erw [WP.spec_ok]
  exact out

end seedbed_typescript.parser.driver.chain
