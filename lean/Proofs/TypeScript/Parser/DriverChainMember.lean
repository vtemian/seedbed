import Proofs.TypeScript.Parser.DriverChainAppend
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

structure Trial (l : Loop) where
  start : full.Parser
  ext : full.Extends l.t start
  same : start.log.tokens = l.t.log.tokens

structure Trail {l : Loop} (d : Trial l) where
  u : full.Parser
  pos : Usize
  bangs : alloc.vec.Vec Usize
  xs : List Full.Suffix
  tr : Initial.Derivation
  grow : full.Extends d.start u
  parts : full.Parts l.p.source u l.c.stop.val (bangs.val.map bang) xs pos.val
  bound : pos.val ≤ l.p.source.length
  seen : u.log.tokens.map specToken = l.t.log.tokens.map specToken ++ tr.tokens

namespace Trail

variable {l : Loop} {d : Trial l}

abbrev plan (z : Trail d) :=
  l.plan z.u z.pos (.Member l.c d.start.log.live z.bangs) (d.ext.trans z.grow)

abbrev memberReply (z : Trail d) :=
  Full.optionalAction l.p.source l.p.ctx l.p.read z.pos.val .member

def Final (z : Trail d) : Prop :=
  l.step = Initial.prependReply z.tr (Full.optionalPush z.xs z.memberReply)

theorem member_hit (z : Trail d) (eq : z.Final) {out : full.Parser} {action : full.Access}
    {a : Full.Access} {stop : Usize} {last : Initial.Derivation} (ext : full.Extends z.u out)
    (access : full.AccessRel l.p.source out action a)
    (tokens : out.log.tokens.map specToken = z.u.log.tokens.map specToken ++ last.tokens)
    (hit : z.memberReply = .hit a stop.val last) :
    (do let k ← accept z.plan.work action stop
        ok (k, out)) ⦃ k u => l.sends k u ⦄ := by
  have adv := Full.optionalMember_progress z.bound hit
  have lo : l.c.stop.val ≤ z.pos.val := Nat.le_trans (Nat.le_add_right _ _) z.parts.bounds
  have lt := Nat.lt_of_le_of_lt lo adv.1
  have more := (d.ext.trans z.grow).trans ext
  have parts := (l.ready.rel.rest.grow more.2.2.1).append (z.parts.grow ext.2.2.1)
  have room : l.c.rest.val.length + z.bangs.val.length ≤ Usize.max := by
    have le := Nat.le_trans (Nat.le_add_left _ _) parts.bounds
    rw [List.length_append, List.length_map] at le
    exact le.trans (by scalar_tac)
  have step : l.step = .hit (z.xs ++ [⟨a, stop.val⟩]) stop.val (z.tr.append last) := by
    rw [Final] at eq
    rw [eq, hit]
    rfl
  simp only [plan, Loop.plan, accept]
  have deref : (alloc.vec.Vec.deref z.bangs).val = z.bangs.val := by simp [alloc.vec.Vec.deref]
  rw [Std.bind_assoc]
  apply WP.spec_bind (extend_spec l.c.rest (alloc.vec.Vec.deref z.bangs) (by rw [deref]; exact room))
  intro rest ids
  apply WP.spec_bind (l.append_spec more rest (by rw [ids, deref]; exact parts) access
    (by simp [tokens, z.seen, Initial.Derivation.append]) step adv lt)
  intro k done
  rw [WP.spec_ok]
  exact done

theorem member_spec (z : Trail d) (eq : z.Final) :
    optional.call z.plan.work ⦃ k => l.sends k z.u ⦄ := by
  have h : z.plan.Ready z.u := ⟨.refl z.grow.2.1, rfl⟩
  have prop : l.Propagates z.memberReply := by
    intro why _ bad
    unfold Final at eq
    rw [eq, bad]
    rfl
  rw [optional.call, WP.spec_ok]
  apply h.call (by intro bad; cases bad)
  constructor
  · intro out a v stop tr more rel tokens hit
    exact z.member_hit eq more rel tokens hit
  · intro out ready miss
    have ext := z.grow.trans ready.ext
    simp only [plan, Loop.plan, chain.miss]
    apply WP.spec_bind (trace.Trace.rollback d.ext.2.1 ext.2.1 ext.2.2.2)
    rintro log ⟨valid, _, same⟩
    rw [WP.spec_ok]
    have grow : full.Extends d.start { out with log } :=
      ⟨ext.1, valid, ext.2.2.1, by simp [same]⟩
    apply l.closed (d.ext.trans grow) (same.trans d.same)
    change z.memberReply = .fail .miss at miss
    unfold Final at eq
    rw [eq, miss]
    rfl
  · intro out target ext err
    apply optional.pending_post l.p.valid
      ((l.ready.ext.trans (d.ext.trans z.grow)).trans ext)
    exact l.failure (by intro bad; cases bad) (prop _ (by intro bad; cases bad) err)
  · intro out e ext ne err
    exact l.rejected prop (d.ext.trans z.grow) ext ne err

end Trail
end seedbed_typescript.parser.driver.chain
