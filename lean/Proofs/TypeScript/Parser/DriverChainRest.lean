import Proofs.TypeScript.Parser.DriverChainBangs
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

theorem Loop.next_spec (l : Loop) :
    next (l.p.q l.c.stop) l.p.s.log.live l.c ⦃ k => l.sends k l.t ⦄ := by
  let p := l.plan l.t l.c.stop (.Tagged l.c) (.refl l.ready.ext.2.1)
  have ready : p.Ready l.t := ⟨.refl l.ready.ext.2.1, rfl⟩
  have prop : l.Propagates (Full.optionalAction l.p.source l.p.ctx l.p.read l.c.stop.val .tagged) := by
    intro why ne err
    rw [step, Full.optionalContinuation, err]
    cases why <;> first | rfl | contradiction
  simp only [next, optional.tag, WP.spec_ok]
  apply ready.tag (post := l.post)
  constructor
  · intro out a v stop tr ext rel tokens hit
    exact l.tagged_hit ext rel tokens hit
  · intro out ok miss
    exact l.after_tag_miss ok.ext ok.same miss
  · intro out target ext err
    apply optional.pending_post l.p.valid (l.ready.ext.trans ext)
    exact l.failure (by intro bad; cases bad) (prop _ (by intro bad; cases bad) err)
  · intro out e ext ne err
    exact l.rejected prop (.refl l.ready.ext.2.1) ext ne err

theorem State.rest_spec (p : State) (fuel : Nat) : p.Recur fuel := by
  induction fuel with
  | zero =>
    intro t c v tr ready room
    exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    intro t c v tr ready room
    exact Loop.next_spec ⟨p, t, c, v, tr, fuel, ready, room, ih⟩

end seedbed_typescript.parser.driver.chain
