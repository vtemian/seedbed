import Proofs.TypeScript.Parser.DriverSeriesTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

private def blank (s : full.Parser) (q : full.Request) : list.Head :=
  ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩

private theorem first_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (level : Level)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val)
    (bound : q.pos.val ≤ src.spec.bytes.length) :
    Goal src s q.depth.val q.pos.val (level.spec.initial src.spec ctx (calls src q.depth.val)
      q.pos.val none (level.spec.read (calls src q.depth.val) ctx q.pos.val))
      (ask ⟨level, blank s q, none⟩ q.pos level.child .First) s := by
  let head : Head := ⟨level, blank s q, none⟩
  rw [read_eq]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := q) level.child level.plain hm hc h)
  intro r t answer
  obtain ⟨ext, reply⟩ := answer
  rw [driver.resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, blank]
      apply cursor_pending_spec h ext
      rw [reply.2]
      rfl
    | Parse e =>
      cases e <;> simp only [resume, retry, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ok, seen⟩ := reply
    have progress := nodeProgress level.child level.strict bound hit
    obtain ⟨item, unpacked, parsed⟩ := cursor.unpack_spec ok progress.1.le
    rw [parsed.end_eq] at progress
    rw [hit, parsed.end_eq]
    let marks := level.spec.marked "first" q.pos.val item.stop.val none tr
    have valid := list.Head.Valid.initial src.spec t s.log.live q.pos q.depth q.context
      q.pos (Nat.le_refl _) bound
    have step := advance_spec src s t head ctx q.depth.val q.pos.val [] item v marks
      (src.spec.bytes.length - item.stop.val + 1) h wide ih hm hc rfl rfl ext valid
      (by intro a eq; cases eq) ⟨rfl, parsed.node_rel, parsed.lo, parsed.gap, parsed.bound⟩
      progress.1 (by rw [seen]; unfold marks; cases level <;> rfl) (Nat.lt_succ_self _)
    have accepted : accept src t head .First item = advance src t head item := by
      unfold accept
      split <;> rfl
    simp only [resume, unpacked, Std.bind_ok]
    rw [accepted]
    exact step

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (level : Level)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q level ⦃ next u => Goal src s q.depth.val q.pos.val
      (level.spec.reply src.spec ctx (calls src q.depth.val) q.pos.val) next u ⦄ := by
  rw [start, Full.TypeSeries.reply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro token hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases token with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok op =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal =
        .ok (specToken op) := hs.symm
    have valid := (reader.scan_valid scan).1.1.bounds
    have bound := Nat.le_trans valid.1 valid.2
    simp only [specScan, trace.Trace.checkpoint, list.begin_eq, separator_eq, kind_eq,
      op_eq, Std.bind_ok, decide_eq_true_iff, show (specToken op).kind = specTokenKind op.kind by rfl]
    by_cases hk : specTokenKind op.kind = level.spec.token
    case neg =>
      simp only [ite_eq_right hk, member_eq, request_eq, Std.bind_ok, WP.spec_ok]
      exact first_spec src s q level ctx hm hc h wide ih bound
    have ne : (specToken op).kind ≠ .eof := by
      change specTokenKind op.kind ≠ _
      rw [hk]
      cases level <;> decide
    have progress : q.pos.val < op.span.stop.val ∧ op.span.stop.val ≤ src.spec.bytes.length :=
      reader.scan_progress scan ne
    have left := (reader.scanned_bounds (x := op) scan).1
    let head : Head := ⟨level, blank s q, some op.span.start⟩
    let done := level.spec.initial src.spec ctx (calls src q.depth.val)
      q.pos.val (some (specToken op))
    simp only [ite_eq_left hk]
    apply separate_spec src s s head ctx q.depth.val q.pos.val op done (.refl h)
    intro t ext pushed
    refine ⟨h, wide, ih, hm.trans (congrArg specMode ext.1.symm), hc, rfl, rfl, ext,
      progress.2, fun _ => rfl, ?_⟩
    intro u item v tr grow node lo tokens
    have ok := list.Head.Valid.initial src.spec u s.log.live q.pos q.depth q.context q.pos
      (Nat.le_refl _) bound
    let marks := level.spec.marked "leading" q.pos.val item.stop.val (some (specToken op)) tr
    have history : trace.view u.log.entries = trace.view s.log.entries ++ marks.observed := by
      have quiet : level.spec.owner ≠ .left_hand_side ∧
          level.spec.owner ≠ .import_type := by cases level <;> decide
      simp [tokens, pushed, marks, Full.TypeSeries.marked, quiet.1, quiet.2]
    exact advance_spec src s u head ctx q.depth.val q.pos.val [] item v marks
      (src.spec.bytes.length - item.stop.val + 1) h wide ih hm hc rfl rfl (ext.trans grow) ok
      (fun a eq => by cases eq; exact left.trans lo) (node.weaken progress.1.le)
      (Nat.lt_of_lt_of_le progress.1 lo)
      history (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.type_series
