import Proofs.PHP.Scan
import Proofs.PHP.Transition
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial.parser

def specRows (rs : alloc.vec.Vec Row) := rs.val.map specRow

def specUnexpected (e : Unexpected) : Spec.PHP.Initial.Error :=
  .unexpected (specExpected e.expected) (specToken e.start.val e.token)

def specResult : core.result.Result (alloc.vec.Vec Row) Unexpected →
    Except Spec.PHP.Initial.Error (List Spec.PHP.Initial.Row)
  | .Ok rs => .ok (specRows rs)
  | .Err e => .error (specUnexpected e)

def endPos : Nat → List Token → Nat
  | pos, [] => pos
  | _, t :: ts => endPos t.stop.val ts

def runTokens (s : Spec.PHP.Initial.State) (pos : Nat) (ts : List Token) :=
  Spec.PHP.Initial.run (endPos pos ts) s ((expand pos ts).filterMap Spec.PHP.Initial.terminal)

private theorem projected_ne (pos : Nat) (ts : List Token) :
    (expand pos ts).filterMap Spec.PHP.Initial.terminal ≠ [] := by
  induction ts generalizing pos with
  | nil => exact List.cons_ne_nil _ _
  | cons t ts ih =>
    rw [expand, List.filterMap_cons]
    split
    · exact ih _
    · exact List.cons_ne_nil _ _

private theorem run_cons (s : Spec.PHP.Initial.State) (pos : Nat) (t : Token) (ts : List Token) :
    runTokens s pos (t :: ts) =
      match Spec.PHP.Initial.terminal (specToken pos t) with
      | none => runTokens s t.stop.val ts
      | some x => (Spec.PHP.Initial.advance s x).bind fun next => runTokens next t.stop.val ts := by
  unfold runTokens
  rw [endPos, expand, List.filterMap_cons]
  cases Spec.PHP.Initial.terminal (specToken pos t)
  · rfl
  · dsimp only
    rw [Spec.PHP.Initial.run, ite_eq_right (fun h => projected_ne _ _ h.2)]

theorem terminal_spec (raw : Token) (pos : Nat) :
    terminal raw ⦃ r => r.map (specToken pos) = Spec.PHP.Initial.terminal (specToken pos raw) ⦄ := by
  obtain ⟨k, stop⟩ := raw
  cases k <;> simp only [terminal, WP.spec_ok] <;> rfl

theorem append_spec (rs : alloc.vec.Vec Row) (emit : Emit)
    (bound : rs.val.length + (specEmit emit).length ≤ Usize.max) :
    append rs emit ⦃ r => specRows r = specRows rs ++ specEmit emit ⦄ := by
  unfold append
  cases emit with
  | Zero => simp [specEmit]
  | One a =>
    have room : rs.val.length < Usize.max := bound
    step with alloc.vec.Vec.push_spec rs a room as ⟨zs, hz⟩
    simp [specRows, hz, specEmit]
  | Two a b =>
    have room : rs.val.length + 1 < Usize.max := bound
    step with alloc.vec.Vec.push_spec rs a (Nat.le_of_succ_le room) as ⟨xs, hx⟩
    have fit : xs.val.length < Usize.max := by simpa [hx]
    step with alloc.vec.Vec.push_spec xs b fit as ⟨zs, hz⟩
    simp [specRows, hz, hx, specEmit]

theorem finish_spec (rows : alloc.vec.Vec Row) (m : Mode) (pos : Usize) :
    finish rows m pos ⦃ r => specResult r =
      if specMode m = .top then .ok (specRows rows)
      else .error (.unexpected (specMode m).expected (Spec.PHP.Initial.eof pos.val)) ⦄ := by
  cases m <;> simp only [finish, WP.spec_ok] <;> rfl

private theorem driver (ts : Slice Token) (i start : Usize) (mode : Mode) (rows : alloc.vec.Vec Row)
    (s : Spec.PHP.Initial.State) (hm : specMode mode = s.phase.mode) (hr : specRows rows = s.rows)
    (fit : rows.val.length + s.phase.mode.credit ≤ i.val) :
    parse_tokens_loop ts rows mode start i ⦃ r => specResult r =
      (runTokens s start.val (ts.val.drop i.val)).map Spec.PHP.Initial.encode ⦄ := by
  unfold parse_tokens_loop
  dsimp only
  split
  next =>
    have hi : i.val < ts.val.length := by scalar_tac
    step as ⟨raw, hraw⟩
    rw [List.drop_eq_getElem_cons hi, ← hraw, run_cons]
    step with terminal_spec raw start.val as ⟨p, hp⟩
    rw [← hp]
    cases p with
    | none =>
      step as ⟨j, hj⟩
      rw [← hj]
      exact driver ts j raw.stop mode rows s hm hr (by scalar_tac)
    | some t =>
      step as ⟨r, ht⟩
      rw [hm] at ht
      cases r with
      | Err e =>
        have he := Spec.PHP.Initial.transition_miss (s := s) (want := specExpected e) ht.symm
        simp [he, specResult, specUnexpected, Except.bind, Except.map]
      | Ok pair =>
        obtain ⟨m, out⟩ := pair
        have hit : Spec.PHP.Initial.transition s.phase.mode (specToken start.val t) =
            .ok (specMode m, specEmit out) := ht.symm
        obtain ⟨next, ha, hn, hs⟩ := Spec.PHP.Initial.transition_hit (s := s) hit
        have h := Nat.add_le_add_left (Spec.PHP.Initial.transition_bound hit) rows.val.length
        rw [← Nat.add_assoc, ← Nat.add_assoc] at h
        have size := h.trans (Nat.succ_le_succ fit)
        have room : rows.val.length + (specEmit out).length ≤ Usize.max := by scalar_tac
        step with append_spec rows out room as ⟨rs, he⟩
        step as ⟨j, hj⟩
        have nextFit : rs.val.length + next.phase.mode.credit ≤ j.val := by
          have hl := congrArg List.length he
          simp only [specRows, List.length_map, List.length_append] at hl
          rw [hl, hn, hj]
          exact size
        simp only [Option.map_some, ← hj, ha]
        exact driver ts j raw.stop m rs next hn.symm (by rw [he, hr, hs]) nextFit
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    have e : runTokens s start.val [] = Spec.PHP.Initial.finish s start.val := by
      simp [runTokens, endPos, expand, Spec.PHP.Initial.terminal, Spec.PHP.Initial.run, Spec.PHP.Initial.eof]
    rw [e, Spec.PHP.Initial.finish_mode, ← hm, ← hr]
    exact finish_spec rows mode start
termination_by ts.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem parse_tokens_spec (ts : Slice Token) :
    parse_tokens ts ⦃ r => specResult r =
      (runTokens ⟨[], .top⟩ 0 ts.val).map Spec.PHP.Initial.encode ⦄ := by
  unfold parse_tokens
  exact driver ts 0#usize 0#usize .Top (alloc.vec.Vec.new Row) ⟨[], .top⟩ rfl rfl (Nat.le_refl _)

end seedbed_php.initial.parser
