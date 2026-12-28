import Proofs.TypeScript.Parser.Trace
import Proofs.TypeScript.Parser.ParserLogical
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_trace

open Spec.TypeScript

theorem duplicate_spec (t : token.Token) :
    duplicate t ⦃ item => specToken item = specToken t ⦄ := by
  unfold duplicate alloc.vec.Vec.with_capacity
  have asSlice : (alloc.vec.Vec.deref t.leading).val = t.leading.val := by
    simp [alloc.vec.Vec.deref]
  have room : (alloc.vec.Vec.new token.Trivia).val.length +
      (alloc.vec.Vec.deref t.leading).val.length ≤ Usize.max := by
    rw [asSlice]
    change 0 + t.leading.val.length ≤ Usize.max
    scalar_tac
  step with reader.join_spec (alloc.vec.Vec.new token.Trivia)
    (alloc.vec.Vec.deref t.leading) room as ⟨leading, eq⟩
  rw [asSlice] at eq
  change leading.val = t.leading.val at eq
  simp [specToken, eq]

def Written (log : trace.Trace) (xs : List Token)
    (r : core.result.Result Unit error.ParseError) (out : trace.Trace) : Prop :=
  out.Valid ∧
  ((r = .Err .TooLarge ∧ Usize.max ≤ out.slots.val.length) ∨
    (r = .Ok () ∧ out.tokens.map specToken = log.tokens.map specToken ++ xs))

private theorem item_spec (prior : trace.Trace) (valid : prior.Valid) (i : Usize)
    {before after : List Token} {t : Token}
    (seen : prior.tokens.map specToken = before ++ t :: after) (start : i.val = before.length) :
    prior.token i ⦃ x => ∃ a, x = some a ∧ specToken a = t ⦄ := by
  step with trace.Trace.trace_token_spec prior i valid as ⟨r, hr⟩
  have found := congrArg (fun ts => ts[i.val]?) seen
  rw [List.getElem?_map, ← hr, start, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero] at found
  exact Option.map_eq_some_iff.mp found

private theorem append_loop_spec (prior out : trace.Trace) (tokens : text.Span) (i : Usize)
    (valid : prior.Valid) (ok : out.Valid) (before xs after : List Token)
    (seen : prior.tokens.map specToken = before ++ xs ++ after)
    (start : i.val = before.length) (stop : tokens.stop.val = (before ++ xs).length) :
    append_loop prior out tokens.stop i ⦃ r log => Written out xs r log ⦄ := by
  induction xs generalizing out i before with
  | nil =>
    have done : i.val = tokens.stop.val := by simpa [start] using stop.symm
    unfold append_loop
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨ok, .inr ⟨rfl, by simp⟩⟩
  | cons t xs ih =>
    have room : i.val < tokens.stop.val := by
      rw [start, stop, List.length_append, List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    unfold append_loop
    rw [ite_eq_left (by scalar_tac)]
    rw [List.append_assoc, List.cons_append] at seen
    apply WP.spec_bind (item_spec prior valid i seen start)
    rintro r ⟨item, rfl, eq⟩
    apply WP.spec_bind (duplicate_spec item)
    intro copy same
    step with trace.Trace.trace_push_spec out copy ok as ⟨result, log, post⟩
    rcases post with ⟨rfl, rfl, full⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ok, .inl ⟨rfl, by rw [← full]; exact ok⟩⟩
    step as ⟨cf, hcf⟩
    subst cf
    step as ⟨j, hj⟩
    apply WP.spec_mono (ih log j hv (before ++ [t]) (by simp [seen])
      (by simp [hj, start]) (by simp [stop]))
    rintro ⟨answer, dest⟩ ⟨vd, size | ⟨rfl, copied⟩⟩
    · exact ⟨vd, .inl size⟩
    exact ⟨vd, .inr ⟨rfl, by simp [copied, ht, same, eq]⟩⟩

theorem append_spec (prior out : trace.Trace) (tokens : text.Span)
    (valid : prior.Valid) (ok : out.Valid) {xs : List Token}
    (part : ∃ before after, prior.tokens.map specToken = before ++ xs ++ after ∧
      tokens.start.val = before.length ∧ tokens.stop.val = (before ++ xs).length) :
    append prior out tokens ⦃ r log => Written out xs r log ⦄ := by
  obtain ⟨before, after, seen, start, stop⟩ := part
  exact append_loop_spec prior out tokens tokens.start valid ok before xs after seen start stop

end seedbed_typescript.parser.full.file_trace
