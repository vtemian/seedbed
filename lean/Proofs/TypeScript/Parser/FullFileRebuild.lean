import Proofs.TypeScript.Parser.FullFileSelected
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

variable {src : Slice U8} {original s u : full.Parser} {plan : Plan} {p : Point}
  {c : Full.FileCursor (specSource src) plan.kind.spec} {t : token.Token}

private def rebuilt (plan : Plan) (s : full.Parser) :
    core.result.Result (full.Items × text.Span) dispatch.StageError → Output
  | .Err e => .Err e
  | .Ok (items, eof) => .Ok ⟨plan.kind, s, items, eof, plan.entries,
      some (plan.original, plan.candidates.val.head?)⟩

private theorem loop_spec {s : full.Parser} {p : Point}
    {c : Full.FileCursor (specSource src) plan.kind.spec} (h : Ready src original plan s p c)
    (values : alloc.vec.Vec full.NodeId)
    (before : List (Full.FileElement (specSource src) plan.kind.spec))
    (nodes : full.Resolved (specSource src) s values.val (before.map Full.FileElement.node))
    (trace : s.log.tokens.map specToken = before.flatMap fun e => e.trace.tokens)
    (size : values.val.length ≤ p.pos.val) :
    replay_loop p src plan.kind plan.depth plan.entries plan.candidates plan.original s values ⦃ r out => Answer (specSource src) plan.kind original
      plan.entries.val plan.depth.val (some plan.candidates.val.head?) before h.rows (rebuilt plan out r) ⦄ := by
  unfold replay_loop
  apply WP.spec_bind (advance_spec h)
  rintro ⟨r, out⟩ result
  cases r with
  | Err err =>
    erw [WP.spec_ok]
    exact result
  | Ok step =>
    cases step with
    | Eof span =>
      obtain ⟨eof, endFile, sp, valid, same, mode, traceEq⟩ := result
      simp only [statements_eq, Std.bind_ok]
      erw [WP.spec_ok]
      refine ⟨[], _, _, endFile, rfl, h.mode.trans (congrArg specMode mode.symm), valid,
        ?_, h.prior, rfl, rfl, ?_, sp, ?_⟩
      · simp only [same]
        exact h.nodes
      · rw [List.append_nil]
        exact represents_items h.bound (nodes.grow (by rw [same]))
      · simp [traceEq, trace]
    | SelectedStatement id next =>
      obtain ⟨item, e, taken, rfl, pos, ready⟩ := result
      have progress : p.pos.val < next.pos.val := by
        rw [pos, ← taken.node.1, ← taken.start]
        exact e.progress.1
      step with alloc.vec.Vec.push_spec values item.id (by scalar_tac) as ⟨ids, pushed⟩
      rw [taken.select]
      apply WP.spec_mono (loop_spec ready ids (before ++ [e])
        (by rw [pushed, List.map_append]; exact (nodes.grow taken.nodes).push taken.node.2.2)
        (by simp [taken.trace, trace])
        (by rw [pushed, List.length_append, List.length_singleton]
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt size progress)))
      rintro ⟨answer, dest⟩ valid
      have rows : ready.rows = Full.selectionRows true e.stop e.progress.2
          (Full.nextCursor true c e.stop) := by
        unfold Ready.rows
        congr 1
        rw [pos, taken.node.1]
      rw [rows] at valid
      exact Answer.unshift valid
termination_by (specSource src).length - p.pos.val
decreasing_by
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le progress ready.bound) progress

private theorem replay_spec (src : Slice U8) (original : full.Parser) (plan : Plan)
    (first : Full.FirstRows (specSource src) plan.kind.spec)
    (h32 : U32.max < Usize.max) (regular : plan.kind.spec.ambient = false)
    (prior : plan.original = original.log) (valid : original.log.Valid)
    (mode : plan.kind.spec.mode = specMode original.mode)
    (entries : file.Entries (specSource src) original plan.entries.val first)
    (marks : plan.candidates.val = first.map (fun x => x.mark.candidate))
    (path : Full.FirstPath (specSource src) plan.kind.spec 0 first) :
    replay src plan {original with log := ⟨alloc.vec.Vec.new token.Token, 0#usize⟩} ⦃ r out =>
      Answer (specSource src) plan.kind original plan.entries.val plan.depth.val (some plan.candidates.val.head?) []
        (Full.selectionRows true 0 (Nat.zero_le _)
          (Initial.AwaitCursor.beginFile Full.FirstElement.mark plan.kind.spec true first))
          (rebuilt plan out r) ⦄ := by
  rw [replay]
  have rows := file_cursor.Rows.first entries marks
  have asSlice : (alloc.vec.Vec.deref plan.candidates).val = plan.candidates.val :=
    by simp [alloc.vec.Vec.deref]
  apply WP.spec_bind (file_cursor.begin_spec regular (flags := alloc.vec.Vec.deref plan.candidates)
    (i := 0#usize) (ids := plan.entries.val) (s := original) (es := first)
    (by rw [asSlice]; exact rows))
  intro k ok
  rw [asSlice] at ok
  let s := {original with log := ⟨alloc.vec.Vec.new token.Token, 0#usize⟩}
  have ready : Ready src original plan s ⟨0#usize, k⟩
      (Initial.AwaitCursor.beginFile Full.FirstElement.mark plan.kind.spec true first) :=
    ⟨h32, regular, prior, valid, mode, Nat.zero_le _, by simp [s], ok, Nat.zero_le _,
      path.begin_aligned true⟩
  exact loop_spec ready (alloc.vec.Vec.new full.NodeId) [] rfl rfl (Nat.zero_le _)

private theorem first_candidate_spec (plan : Plan) :
    plan.first_candidate ⦃ r => r = plan.candidates.val.head? ⦄ := by
  rw [Plan.first_candidate]
  cases h : plan.candidates.val with
  | nil =>
    have empty : alloc.vec.Vec.is_empty plan.candidates = ok true := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, h]
    rw [empty, Std.bind_ok]
    simp
  | cons x xs =>
    have full : alloc.vec.Vec.is_empty plan.candidates = ok false := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, h]
    have index : 0 < plan.candidates.val.length := by simp [h]
    simp only [full, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    step as ⟨hit, eq⟩
    simp [eq, h]

theorem rebuild_spec (src : Slice U8) (original : full.Parser) (plan : Plan)
    (first : Full.FirstRows (specSource src) plan.kind.spec)
    (h32 : U32.max < Usize.max) (regular : plan.kind.spec.ambient = false)
    (prior : plan.original = original.log) (valid : original.log.Valid)
    (mode : plan.kind.spec.mode = specMode original.mode)
    (entries : file.Entries (specSource src) original plan.entries.val first)
    (marks : plan.candidates.val = first.map (fun x => x.mark.candidate))
    (path : Full.FirstPath (specSource src) plan.kind.spec 0 first) :
    rebuild src plan {original with log := ⟨alloc.vec.Vec.new token.Token, 0#usize⟩} ⦃ r =>
      Answer (specSource src) plan.kind original plan.entries.val plan.depth.val (some plan.candidates.val.head?) []
        (Full.selectionRows true 0 (Nat.zero_le _)
          (Initial.AwaitCursor.beginFile Full.FirstElement.mark plan.kind.spec true first)) r ⦄ := by
  rw [rebuild]
  apply WP.spec_bind (replay_spec src original plan first h32 regular prior valid mode
    entries marks path)
  rintro ⟨r, out⟩ result
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact result
  | Ok pair =>
    obtain ⟨items, eof⟩ := pair
    step as ⟨cf, hcf⟩
    subst cf
    step with first_candidate_spec plan as ⟨flag, same⟩
    subst flag
    exact result

end seedbed_typescript.parser.full.file_reparse
