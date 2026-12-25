import Proofs.TypeScript.Parser.DriverJSDocOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_type

open Spec.TypeScript

private abbrev fallback (src : reader.Input) (head : Head) (ctx : Initial.Context) :=
  finish src head ctx (Full.jsdocCore (inside src head) ctx head.q.pos.val (calls src head))

private theorem stable_fallback (src : reader.Input) (head : Head) (ctx : Initial.Context) :
    Full.Read.StableReply src.spec.bytes ctx.mode (fallback src head ctx) :=
  Full.Read.stable_typed (Full.incremental Full.driverRules) src.spec ctx head.q.pos.val
    head.q.depth.val

private theorem leave_fail (src : Full.Read.Input) (mode : Mode) (why : Initial.Failure) :
    src.leave (α := Full.Node) mode (.fail why) = .fail why := by
  rcases src with ⟨_, _ | _, _⟩ <;> rfl

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}

private theorem typed_spec [src.Fresh] (a : Ready src s head ctx)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries) :
    typed src t head ⦃ next u => returns src s head ctx (fallback src head ctx) next u ⦄ := by
  have stable := stable_fallback src head ctx
  simp only [fallback, Full.jsdocCore, inside] at stable
  simp only [typed, reader.Input.with_entry_eq, Std.bind_ok, fallback, Full.jsdocCore, inside]
  apply WP.spec_bind (reader.scan_doc_spec (src.entered head.q.pos) head.q.pos .Normal t.mode)
  intro x hs
  simp only [specGoal, ← a.modeAt ext, reader.Input.entered_spec] at hs
  rw [← hs] at stable ⊢
  cases x with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, leave_fail ..⟩
  | Ok first =>
    have bounds := reader.scanned_bounds (x := first) hs.symm
    have advance := (reader.scan_valid (t := specToken first) hs.symm).1.1.bounds.1
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show specTokenKind .KwModule = .kwModule by rfl,
      show specTokenKind .Ellipsis = .ellipsis by rfl] at stable ⊢
    by_cases kw : specTokenKind first.kind = .kwModule
    · have ne : specTokenKind first.kind ≠ .ellipsis := by rw [kw]; decide
      simp only [ite_eq_left kw, ite_eq_right ne, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, ht, leave_fail ..⟩
    simp only [ite_eq_right kw] at stable ⊢
    by_cases dots : specTokenKind first.kind = .ellipsis
    case neg =>
      simp only [ite_eq_right dots] at stable
      simp only [ite_eq_right dots, WP.spec_ok]
      exact a.call_operand (dots := none) ext ht stable
    simp only [ite_eq_left dots] at stable ⊢
    step with trace.Trace.push_entries t.log first ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, size⟩ | ⟨rfl, hv, _, tokens⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, Or.inr
        (size ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    have more := full.Extends.append_log (s := t) hv tokens
    rw [WP.spec_ok]
    exact a.call_operand (dots := some first) (ext.trans more)
      ⟨by rw [← ht]; exact tokens, advance, bounds.1⟩ stable

private theorem after_path_keep {r : Reply} (ne : r ≠ .Err (.Parse .Miss)) :
    after_path src t head r = leave src t head.saved r := by
  cases r with
  | Ok => rfl
  | Err e =>
    cases e with
    | Pending => rfl
    | Parse e => cases e <;> first | rfl | exact False.elim (ne rfl)

private theorem call_path [src.Fresh] (a : Ready src s head ctx) :
    returns src s head ctx (Initial.choiceReply
      (Initial.markReply .jsdoc_parameter_type "namepath" head.q.pos.val
        (calls src head .jsdoc_namepath_type ctx head.q.pos.val))
      (fallback src head ctx))
      (.Doc (.Node .JsdocNamepathType) head.q (.Types (.DocPath head)) head.q.pos) s := by
  apply Delivers.doc (Nat.lt_succ_self _)
    (a.children s head.q (.Node .JsdocNamepathType) ctx rfl a.mode a.context a.valid)
  intro r t post
  change dispatch.StagePost (NodeValue src.spec.bytes) s r t
    (Full.Read.run (Full.incremental Full.driverRules) (src.entered head.q.pos).spec
      head.q.depth.val .jsdoc_namepath_type ctx head.q.pos.val) at post
  rw [reader.Input.entered_spec] at post
  rw [resume, resume_type]
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    have eq : calls src head .jsdoc_namepath_type ctx head.q.pos.val = .fail .miss := post.2.2
    rw [eq]
    exact typed_spec a post.1 post.2.1
  rw [after_path_keep miss, a.saved]
  have result := ((post.cursor head.q.pos.val).tagged .jsdoc_parameter_type "namepath"
    head.q.pos.val).keep miss (fallback src head ctx)
  have path := Full.Read.stable_entered (Full.incremental Full.driverRules) src.spec
    head.q.pos.val head.q.depth.val .jsdoc_namepath_type ctx head.q.pos.val
  exact leave_spec (src := src) a.valid (a.modeAt post.1)
    ((path.mark .jsdoc_parameter_type "namepath" head.q.pos.val).choice
      (stable_fallback src head ctx)) result

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children (src.entered q.pos) q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .jsdoc_parameter_type ctx q.pos.val)) next s ⦄ := by
  let head : Head :=
    ⟨{ q with context := { q.context with in_jsdoc := true } }, s.log.live⟩
  have ready : Ready src s head (ctx.enter .jsdoc) :=
    ⟨hm, by simp only [head, hc]; rfl, rfl, h, h32, ih⟩
  have beginEq : start s q =
      ok (.Doc (.Node .JsdocNamepathType) head.q (.Types (.DocPath head)) head.q.pos) := by
    simp only [start, trace.Trace.checkpoint, Std.bind_ok, head]
  rw [beginEq, WP.spec_ok, Full.run_incremental_jsdoc_parameter_type _ rfl]
  exact call_path ready

end seedbed_typescript.parser.driver.jsdoc_type
