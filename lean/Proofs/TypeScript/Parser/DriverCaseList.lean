import Proofs.TypeScript.Parser.DriverCaseListItem
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.case_list

open Spec.TypeScript
open list (Head)

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {d start inside pos : Nat} {values : List Full.Node} {first : Initial.Derivation}

private theorem State.close_spec (h : State src s t head ctx d start inside pos values first)
    (mode : ctx.mode = specMode s.mode) (h32 : U32.max < Usize.max) :
    close src t head ⦃ next u => Goal src s d first (Full.caseClose (specSource src) ctx start
      ⟨⟨inside, pos⟩, values, false⟩ pos) next u ⦄ := by
  rw [close, Full.caseClose]
  apply WP.spec_bind (import_token.take_spec src t head.items.span.stop .RightBrace .Required ctx
    (mode.trans (congrArg specMode h.ext.1.symm)) h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨ext, result⟩
  simp only [import_token.Mode.read, show specTokenKind .RightBrace = .rightBrace by rfl,
    ← h.cursor] at result
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss result.2)
    case TooLarge => exact ⟨h.ext.trans ext, result⟩
    all_goals
      refine ⟨h.ext.trans ext, ?_⟩
      rw [result]
      rfl
  | Ok span =>
    obtain ⟨right, _, tr, hit, ⟨hs, rfl, _, low, high⟩, seen⟩ := result
    have rightEnd : right.span.stop = span.stop.val := congrArg Span.stop hs
    have le := h.valid.lo.trans (h.valid.rel.bounds.1.trans (h.cursor.ge.trans low))
    rw [hit, Full.import_bind_hit, rightEnd]
    let node : full.Node := ⟨⟨head.start, span.stop⟩, head.context, .CaseBlock head.items⟩
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val) node =
        some (Full.caseBlockNode ctx start span.stop.val ⟨⟨inside, pos⟩, values, false⟩) := by
      rw [full.decodeNode, ite_eq_left ⟨le, high⟩]
      simp only [node, h.context, (h.valid.grow ext).rel.2, Full.caseBlockNode, specSpan, h.start_eq]
      rfl
    apply WP.spec_mono (publish_spec ext.2.1 h32 hd (full.decodeNode_span hd))
    rintro ⟨k, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨(h.ext.trans ext).trans more, Or.inl size⟩
    exact Delivers.done ⟨(h.ext.trans ext).trans more, _, _, first.append (tr.append {}), rfl,
      ⟨item, rfl, rel⟩, by simp [same, seen, h.seen, Initial.Derivation.append]⟩

private theorem rest_spec (fuel : Nat)
    (h : State src s t head ctx d start inside pos values first)
    (valid : s.log.Valid) (ih : Children src d) (mode : ctx.mode = specMode s.mode)
    (h32 : U32.max < Usize.max) (bound : (specSource src).length - pos < fuel) :
    Goal src s d first (Full.caseRest (specSource src) ctx
      (Initial.run (Full.incremental Full.driverRules) (specSource src) d)
      start inside pos values fuel) (ask head false) t := by
  induction fuel generalizing t head pos values first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    let read := Initial.run (Full.incremental Full.driverRules) (specSource src) d
    let finish := Full.caseClose (specSource src) ctx start ⟨⟨inside, pos⟩, values, false⟩ pos
    let next := fun v p => Full.caseRest (specSource src) ctx read start inside p
      (values ++ [v]) fuel
    have more : ∀ u after v p tr, pos < p → State src s u after ctx d start inside p
        (values ++ [v]) (first.append tr) →
        Goal src s d (first.append tr) (next v p) (ask after false) u := by
      intro u after v p tr lt state
      have remaining := Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt state.high) lt) (Nat.le_of_lt_succ bound)
      exact recur state remaining
    rw [Full.caseRest_step values fuel h.high]
    refine h.step valid ih mode false (Full.controlStep (read .default_clause ctx pos) finish next)
      next ?_ more
    intro u state
    simp only [after_item, Bool.false_eq_true, ↓reduceIte, request_eq, Std.bind_ok, WP.spec_ok]
    refine state.step valid ih mode true finish next ?_ more
    intro out last
    simp only [after_item, ↓reduceIte]
    exact last.close_spec mode h32

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    case_list.start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .case_block ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_case_block _ rfl]
  simp only [case_list.start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .LeftBrace .Token ctx hm h trivial)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftBrace = .leftBrace by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨left, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    have initial := Head.Valid.initial (specSource src) t s.log.live span.start q.depth
      q.context span.stop low high
    simp only [list.begin_eq, request_eq, Std.bind_ok, hit,
      Full.import_bind_hit, show left.span.start = span.start.val from congrArg Span.start hs]
    erw [WP.spec_ok]
    apply Delivers.tagged
    exact rest_spec _ ⟨hc, rfl, rfl, rfl, ext, initial, seen⟩ h ih hm h32 (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.case_list
