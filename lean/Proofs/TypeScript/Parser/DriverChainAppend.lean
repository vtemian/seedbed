import Proofs.TypeScript.Parser.DriverChainState
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

abbrev bang (stop : Usize) : full.Suffix := ⟨.NonNull, stop⟩

private theorem extend_loop_spec (a : alloc.vec.Vec full.Suffix) (b : Slice Usize) (i : Usize)
    (room : a.val.length + (b.val.length - i.val) ≤ Usize.max) :
    extend_loop a b i ⦃ out => out.val = a.val ++ (b.val.drop i.val).map bang ⦄ := by
  unfold extend_loop
  dsimp only
  split
  · have hi : i.val < b.val.length := by scalar_tac
    have space := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hi)) room
    step as ⟨x, hx⟩
    step with alloc.vec.Vec.push_spec a (bang x) space as ⟨values, eq⟩
    step as ⟨j, hj⟩
    have room' : values.val.length + (b.val.length - j.val) ≤ Usize.max := by
      rw [eq, List.length_append, List.length_singleton]
      scalar_tac
    apply WP.spec_mono (extend_loop_spec values b j room')
    intro out ids
    rw [ids, List.drop_eq_getElem_cons hi, ← hx]
    simp [eq, hj]
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by b.val.length - i.val
decreasing_by scalar_decr_tac

theorem extend_spec (a : alloc.vec.Vec full.Suffix) (b : Slice Usize)
    (room : a.val.length + b.val.length ≤ Usize.max) :
    extend a b ⦃ out => out.val = a.val ++ b.val.map bang ⦄ := by
  unfold extend
  exact extend_loop_spec a b 0#usize (by simpa using room)

namespace Loop

variable {u : full.Parser} {stop pos : Usize} {action : full.Access} {a : Full.Access}
  {tr : Initial.Derivation} {xs : List Full.Suffix}

theorem append_spec (l : Loop) (ext : full.Extends l.t u)
    (rest : alloc.vec.Vec full.Suffix)
    (rel : full.Parts l.p.source u l.c.first.stop.val rest.val (l.v.rest ++ xs) pos.val)
    (ok : full.AccessRel l.p.source u action a)
    (tokens : u.log.tokens.map specToken = l.t.log.tokens.map specToken ++ tr.tokens)
    (hit : l.step = .hit (xs ++ [⟨a, stop.val⟩]) stop.val tr)
    (advance : pos.val < stop.val ∧ stop.val ≤ l.p.source.length)
    (lt : l.c.stop.val < stop.val) :
    append (l.p.q pos) l.p.s.log.live {l.c with rest} ⟨action, stop⟩
      ⦃ k => l.sends k u ⦄ := by
  have room : rest.val.length < Usize.max := by
    have le : rest.val.length ≤ pos.val := Nat.le_trans (Nat.le_add_left _ _) rel.bounds
    have upper : stop.val ≤ Usize.max := by scalar_tac
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt le advance.1) upper
  unfold append
  step with alloc.vec.Vec.push_spec rest ⟨action, stop⟩ room as ⟨added, addedEq⟩
  let c : full.Chain := { l.c with rest := added, stop }
  let v : Initial.Chain Full.Node := { l.v with rest := l.v.rest ++ (xs ++ [⟨a, stop.val⟩]) }
  have final : full.SuffixRel l.p.source u ⟨action, stop⟩ ⟨a, stop.val⟩ := ⟨ok, rfl, advance.2⟩
  have all : full.Parts l.p.source u c.first.stop.val c.rest.val v.rest c.stop.val := by
    simp only [c, v, addedEq, ← List.append_assoc]
    exact rel.append (.cons final advance.1 .nil)
  have ready : l.p.Ready u c v (l.first.append tr) :=
    ⟨l.ready.ext.trans ext, ⟨l.ready.rel.question.grow ext.2.2.1, l.ready.rel.first.grow ext.2.2.1,
      all, rfl⟩, advance.2,
      by simp [tokens, l.ready.tokens, Initial.Derivation.append]⟩
  have remaining := Full.access_remaining l.room lt advance.2
  have tail := l.recur ready remaining
  rw [sends, answer, State.answer, Full.chainRest_hit hit lt, Full.prependReply_append]
  exact tail

theorem tagged_hit (l : Loop) (ext : full.Extends l.t u)
    (rel : full.AccessRel l.p.source u action a)
    (tokens : u.log.tokens.map specToken = l.t.log.tokens.map specToken ++ tr.tokens)
    (hit : Full.optionalAction l.p.source l.p.ctx l.p.read l.c.stop.val .tagged =
      .hit a stop.val tr) :
    (do let k ← accept ⟨l.p.q l.c.stop, l.p.s.log.live, .Tagged l.c⟩ action stop
        ok (k, u)) ⦃ k out => l.sends k out ⦄ := by
  have adv := Full.optionalTag_progress l.ready.bound hit
  have got : l.step = .hit ([] ++ [⟨a, stop.val⟩]) stop.val tr := by
    rw [step, Full.optionalContinuation, hit]
    rfl
  rw [accept]
  apply WP.spec_bind (l.append_spec (xs := []) ext l.c.rest
    (by simpa using l.ready.rel.rest.grow ext.2.2.1) rel tokens got adv adv.1)
  intro k done
  rw [WP.spec_ok]
  exact done

end Loop
end seedbed_typescript.parser.driver.chain
