import Proofs.TypeScript.Parser.FullFileSelected
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

private theorem next_stop {src : Source} {kind : Spec.TypeScript.FileKind}
    (xs : Full.FirstRows src kind) (e : Full.FirstElement src kind) (p : Nat) :
    ((e :: xs).getLast?.map (·.item.stop)).getD p =
      (xs.getLast?.map (·.item.stop)).getD e.item.stop := by
  cases xs <;> rfl

private def kept (first : file.FirstPass) :
    core.result.Result full.Items dispatch.StageError → Output
  | .Err e => .Err e
  | .Ok items => .Ok ⟨first.kind, first.state, items, first.eof, first.entries, none⟩

private theorem loop_spec (src : Slice U8) (first : file.FirstPass) (d : Nat)
    (mode : first.kind.spec.mode = specMode first.state.mode) (log : first.state.log.Valid)
    (eof : Token) (last : Initial.scan (specSource src) first.stop.val .normal first.kind.spec.mode =
      .ok eof) (sp : eof.span = specSpan first.eof)
    (i : Usize) (values : alloc.vec.Vec full.NodeId)
    (before : List (Full.FileElement (specSource src) first.kind.spec))
    (rest : Full.FirstRows (specSource src) first.kind.spec) (pos : Nat)
    (hp : pos ≤ (specSource src).length) (path : Full.FirstPath _ _ pos rest)
    (hi : i.val ≤ first.entries.val.length) (size : values.val.length = i.val)
    (entries : file.Entries (specSource src) first.state (first.entries.val.drop i.val) rest)
    (stop : first.stop.val = (rest.getLast?.map (·.item.stop)).getD pos)
    (nodes : full.Resolved (specSource src) first.state values.val (before.map Full.FileElement.node))
    (trace : first.state.log.tokens.map specToken =
      (before.flatMap fun e => e.trace.tokens) ++
        (rest.flatMap fun e => e.item.trace.tokens) ++ [eof]) :
    original_items_loop src first values i ⦃ r => Answer (specSource src) first.kind first.state
      first.entries.val d none before
      (Full.selectionRows false pos hp
        (Initial.AwaitCursor.beginFile Full.FirstElement.mark first.kind.spec false rest))
      (kept first r) ⦄ := by
  induction path generalizing i values before with
  | @finish p word hs endFile =>
    have done : i.val = first.entries.val.length := by
      by_contra le
      have index := Nat.lt_of_le_of_ne hi le
      rw [List.drop_eq_getElem_cons index] at entries
      cases entries
    change first.stop.val = p at stop
    rw [stop, hs] at last
    cases last
    unfold original_items_loop
    rw [ite_eq_left (by scalar_tac)]
    simp only [statements_eq, Std.bind_ok, Initial.AwaitCursor.beginFile,
      Full.selection_eof hs endFile]
    erw [WP.spec_ok]
    refine ⟨[], _, _, rfl, rfl, mode, log, by simp, rfl, rfl, rfl, ?_, sp, ?_⟩
    · rw [List.append_nil, ← stop]
      exact represents_items (by rw [stop]; exact hp) nodes
    · simpa using trace
  | @cons p word x xs hs ne start tail ih =>
    have index : i.val < first.entries.val.length := by
      by_contra last
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt last)] at entries
      cases entries
    rw [List.drop_eq_getElem_cons index] at entries
    cases entries with
    | cons valid remaining =>
      unfold original_items_loop
      rw [ite_eq_right (by scalar_tac)]
      step as ⟨entry, he⟩
      subst entry
      have init : Initial.AwaitCursor.beginFile Full.FirstElement.mark first.kind.spec false
          (x :: xs) = .retain x xs := rfl
      rw [init, Full.selection_retain hs ne start]
      have same := valid.diagnostic
      cases hd : first.entries.val[i.val].diagnostic <;> cases hx : x.diagnostic <;>
        simp only [hd, hx, file.Saved] at same
      case some.some reason why =>
        apply WP.spec_bind (scanner.scan_correct src first.entries.val[i.val].start
          .Normal first.state.mode)
        intro r scan
        simp only [specGoal, ← mode, ← valid.start, start, hs] at scan
        cases r with
        | Err => cases scan
        | Ok item =>
          have tokenEq : specToken item = word := ScanResult.ok.inj scan
          obtain ⟨actual, eq, syn⟩ := file.at_token_eq (t := item) same
          simp only [eq, Std.bind_ok]
          erw [WP.spec_ok]
          exact .inr ⟨_, _, rfl, syn, by rw [tokenEq]⟩
      case none.none =>
        have room : values.val.length < Usize.max := by scalar_tac
        apply WP.spec_bind (alloc.vec.Vec.push_spec values first.entries.val[i.val].item.id room)
        intro ids added
        step as ⟨j, hj⟩
        have endPos := x.item.progress.2
        rw [next_stop] at stop
        apply WP.spec_mono (ih j ids (before ++ [x.item]) endPos (by scalar_tac)
          (by simp [added, size, hj]) (by rw [hj]; exact remaining) stop
          (by rw [added, List.map_append]; exact nodes.push valid.node.2.2)
          (by simp [trace]))
        intro answer post
        exact Answer.unshift post

private theorem original_items_spec {src : Slice U8} {first : file.FirstPass}
    {xs : Full.FirstRows (specSource src) first.kind.spec}
    (h : first.Valid (specSource src) xs) (d : Nat) :
    original_items src first ⦃ r => Answer (specSource src) first.kind first.state
      first.entries.val d none []
      (Full.selectionRows false 0 (Nat.zero_le _)
        (Initial.AwaitCursor.beginFile Full.FirstElement.mark first.kind.spec false xs))
      (kept first r) ⦄ := by
  obtain ⟨word, hs, _, span, trace⟩ := h.endToken
  exact loop_spec src first d h.mode h.log word hs span 0#usize
    (alloc.vec.Vec.new full.NodeId) [] xs 0 (Nat.zero_le _)
    (Full.firstPath_of_success _ h.read) (Nat.zero_le _) rfl h.entries h.stop rfl trace

theorem retain_spec {src : Slice U8} {first : file.FirstPass}
    {xs : Full.FirstRows (specSource src) first.kind.spec}
    (h : first.Valid (specSource src) xs) (d : Nat) :
    retain src first ⦃ r => Answer (specSource src) first.kind first.state first.entries.val d none []
      (Full.selectionRows false 0 (Nat.zero_le _)
        (Initial.AwaitCursor.beginFile Full.FirstElement.mark first.kind.spec false xs)) r ⦄ := by
  rw [retain]
  apply WP.spec_bind (original_items_spec h d)
  intro r result
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact result
  | Ok items =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    exact result

end seedbed_typescript.parser.full.file_reparse
