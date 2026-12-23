import Proofs.TypeScript.Parser.DriverObjectSelect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_function

open Spec.TypeScript object_entry

variable {src : Slice U8} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {mods : Modifiers} {ms : Option full.Items} {first : Initial.Derivation} {start : Usize}

private theorem first_spec {kw : token.Token}
    (groups : Groups (specSource src) t q.pos.val ms mods)
    (hs : Initial.scan (specSource src) q.pos.val .normal ctx.mode = .ok (specToken kw)) :
    accessor_start t ms kw.span.start ⦃ k =>
      ((mods.bind (·.values.head?)).map (·.span.start)).getD (specToken kw).span.start = k.val ∧
        k.val ≤ kw.span.stop.val ⦄ := by
  cases groups with
  | none =>
    rw [accessor_start, WP.spec_ok]
    exact ⟨rfl, (primary.scanned_bounds (x := kw) hs).1⟩
  | some rel head bound =>
    rw [accessor_start]
    apply WP.spec_mono (parameter.start_byte_spec rel head)
    intro k eq
    simp only [Option.bind_some, head, Option.getD_some, eq]
    exact ⟨rfl, bound.trans (Initial.scan_valid hs).1.1.bounds.1⟩

private theorem call_accessor (h : Ready src s t q ctx first)
    (groups : Mods (specSource src) t ms mods) (getter : Bool) (kw : Token)
    (hs : ((mods.bind (·.values.head?)).map (·.span.start)).getD kw.span.start = start.val)
    (lo : start.val ≤ q.pos.val) :
    (do let step ← name_call ⟨q, s.log.live, start, ms, .Accessor getter⟩
        ok (step, t)) ⦃ next u => Nodes src s q
      (Initial.prependReply first (Full.valueAccessorName (specSource src) ctx q.pos.val q.depth.val
        (call src q) getter mods kw)) next u ⦄ := by
  simp only [name_call, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t q (.Node .PropertyName) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (call src q .property_name ctx q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have ext := h.ext.trans more
  simp only [driver.resume, resume_signature, resume, Full.valueAccessorName]
  cases r with
  | Err err =>
    cases err with
    | Pending target => exact pending_spec h.valid ext (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done <;>
        refine ⟨ext, ?_⟩
      case Miss => rw [result.2]; rfl
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨n, rfl, rel⟩, seen⟩ := result
    rw [rel.1] at hit
    have low := lo.trans (Initial.run_hit_le hit)
    have ready := h.grow more (tr := tr) seen
    simp only [hit, Full.import_cut_hit, Full.import_bind_hit, Full.prependReply_append, after_name]
    let k : function_signature.Key := ⟨{q with pos := n.span.stop}, s.log.live, start, q.pos,
      false, false, .Accessor getter ms n.id⟩
    let build : Full.FunctionBuilder := fun ts ps ty =>
      .declaration (Full.Node.valueAccessor ctx getter mods kw v ts ps ty)
    apply WP.spec_bind (function_signature.types_spec src s u k ctx .ordinary build (first.append tr)
      ready.mode h.context h.valid h.wide h.children rfl ext ready.tokens low rfl rfl
      (.accessor (groups.grow more) rel.2.2 hs))
    intro step done
    rw [WP.spec_ok]
    exact done

private theorem keyword_eq (getter : Bool) : keyword getter = ok
    (if getter then token.TokenKind.KwGet else .KwSet) := by
  cases getter <;> rfl

theorem accessor_spec (h : Ready src s t q ctx first)
    (groups : Groups (specSource src) t q.pos.val ms mods) (getter : Bool) :
    accessor src t q (s.log.live, getter) ms ⦃ next u => Nodes src s q
      (Initial.prependReply first (Full.valueAccessorTail (specSource src) ctx q.pos.val
        q.depth.val (call src q) getter mods)) next u ⦄ := by
  rw [accessor, Full.valueAccessorTail, Full.accessorLeadReply]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err err => exact rollback_node h.valid h.ext
  | Ok kw =>
    have word : specTokenKind (if getter then token.TokenKind.KwGet else .KwSet) =
        Full.accessorWord getter := by cases getter <;> rfl
    simp only [specScan, keyword_eq, kind_ne, Std.bind_ok, word,
      show (specToken kw).kind = specTokenKind kw.kind by rfl]
    by_cases same : specTokenKind kw.kind = Full.accessorWord getter
    case neg =>
      simp only [ite_eq_right same, decide_eq_false same, Bool.false_eq_true, ↓reduceIte]
      exact rollback_node h.valid h.ext
    have low := first_spec (q := q) (ctx := ctx) (kw := kw) groups hs.symm
    simp only [ite_eq_left same, decide_eq_true same, Bool.false_eq_true, ↓reduceIte, Full.accessorHead,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    apply WP.spec_bind (scanner.scan_correct src kw.span.stop .Normal t.mode)
    intro next hn
    simp only [specGoal, ← h.mode] at hn
    rw [← hn]
    cases next with
    | Err e => exact rollback_node h.valid h.ext
    | Ok x =>
      simp only [specScan, accessor_signature.name_ahead_eq, Std.bind_ok]
      cases Full.accessorNameAhead (specToken x) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact rollback_node h.valid h.ext
      | true =>
        have escapeEq := type_word.invalid_escape_eq ctx kw
        rw [← h.context] at escapeEq
        simp only [↓reduceIte, escapeEq, Std.bind_ok]
        by_cases escaped : (!ctx.flags.typeProbe &&
            ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
        · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨h.ext, rfl⟩
        simp only [ite_eq_right escaped]
        apply WP.spec_bind low
        rintro k ⟨startEq, lo⟩
        step with trace.Trace.trace_push_spec t.log kw h.ext.2.1 as ⟨r, log, push⟩
        rcases push with ⟨rfl, rfl, top⟩ | ⟨rfl, valid, _, tokens⟩
        · simp only [failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨h.ext, Or.inr (top ▸ (show t.log.live.val ≤ t.log.slots.val.length
            from h.ext.2.1))⟩
        have more : full.Extends t {t with log} := full.Extends.append_log valid tokens
        have ready := (h.grow more (tr := {tokens := [specToken kw]})
          (by simp [groups.recorded, tokens])).atPos kw.span.stop
        simp only [Full.import_bind_hit, Full.prependReply_append]
        exact call_accessor ready groups.mods getter (specToken kw) (start := k) startEq lo

end seedbed_typescript.parser.driver.object_function
