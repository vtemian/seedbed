import Proofs.TypeScript.Parser.DriverJSDocPublish
import Proofs.TypeScript.Parser.DriverTypeAhead
import Proofs.TypeScript.Parser.DriverCursorCarry
import Proofs.TypeScript.Parser.DriverBindingWrap
import Proofs.TypeScript.Parser.DriverArrowRecord
import Spec.TypeScript.Full.JSDocParameterRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript
open binding_element (OptionalNode)

private theorem named_eq (k : token.TokenKind) :
    named k = ok (decide (specTokenKind k = .kwThis ∨ specTokenKind k = .kwNew)) := by
  simp only [named, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .KwThis = .kwThis by rfl, show specTokenKind .KwNew = .kwNew by rfl]
  by_cases first : specTokenKind k = .kwThis <;> simp [first]

private theorem starts_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (hm : ctx.mode = specMode mode)
    (hp : first.span.stop.val ≤ src.spec.bytes.length) :
    starts src mode (full.project ctx) first ⦃ r =>
      r = Full.jsdocLead src.spec ctx (specToken first) ⦄ := by
  simp only [starts, kind_eq, Std.bind_ok, decide_eq_true_eq, Full.jsdocLead,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show specTokenKind .LeftParen = .leftParen by rfl,
    show specTokenKind .RightParen = .rightParen by rfl]
  by_cases hr : specTokenKind first.kind = .rightParen
  · simp only [hr, ↓reduceIte]
    rw [WP.spec_ok]
    simp [Full.parameterOrTypeLead, Full.typeArgumentLead,
      show Initial.NameRole.ordinary.accepts .rightParen = false by decide +kernel]
  simp only [ite_eq_right hr]
  by_cases hl : specTokenKind first.kind = .leftParen
  · simp only [ite_eq_left hl]
    exact type_ahead.ahead_spec src mode ctx first hm hp
  simp [hl, type_ahead.starts_eq src mode ctx first true hm, WP.spec_ok, Full.typeLeadAt,
    Full.parenthesizedTypeLead,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show (specTokenKind first.kind == .rightParen) = false from beq_eq_false_iff_ne.mpr hr]

private def committed (key : Option full.Parsed) (a : Initial.Reply Full.Node) :
    Initial.Reply Full.Node :=
  match key with
  | none => a
  | some p => Initial.cutReply p.span.stop.val a

private theorem committed_hit (key : Option full.Parsed) (v : Full.Node) (stop : Nat)
    (tr : Initial.Derivation) :
    committed key (.hit v stop tr) = .hit v stop tr := by
  cases key <;> rfl

private theorem after_hit_eq (t : full.Parser) (saved : Usize) (q : full.Request)
    (key : Option full.Parsed) {x : dispatch.Value} {item : cursor.Read}
    (unpacked : cursor.unpack x = ok (some item)) :
    after_typed t ⟨saved, q, key⟩ (.Ok x) = cursor.publish t (wrap q key item.node) item.stop := by
  cases key <;> simp only [after_typed, unpacked, Std.bind_ok] <;> rfl

private theorem typed_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (start : Usize) (key : Option full.Parsed) (id : Option Full.Node)
    (label : String) (seen : List Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (hk : OptionalNode src.spec t key id)
    (prior : q.pos.val ≤ start.val)
    (before : ∀ p, key = some p → p.span.stop.val ≤ start.val)
    (blank : key = none → t.log.entries = s.log.entries)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare seen) :
    Delivers src (q.depth.val + 1) (result src q s
      (Full.jsdocParameterFinish ctx q.pos.val label id seen (committed key
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .jsdoc_parameter_type ctx start.val))))
      (.Call (.Node .JsdocParameterType) { q with pos := start }
        (.Types (.DocParameter ⟨s.log.live, q, key⟩))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := { q with pos := start }) .JsdocParameterType rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec start.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .jsdoc_parameter_type ctx start.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_typed, pending]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens,
        by rw [reply.2]; cases key <;> rfl⟩
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        cases key with
        | none =>
          simp only [after_typed, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨grow, reply.1.trans (blank rfl), rfl⟩
        | some p =>
          simp only [after_typed, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨grow, rfl⟩
      all_goals
        rw [after_typed, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; cases key <;> rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, relation, tokens⟩ := reply
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec relation (Full.Read.run_hit_le hit)
    rw [hit, valid.end_eq, committed_hit, Full.jsdocParameterFinish, after_hit_eq _ _ _ _ unpacked]
    exact published (tr := ⟨seen ++ tr.tokens,
      ⟨.jsdoc_parameter, label, q.pos.val, item.stop.val⟩ :: tr.marks⟩) h32 grow hc
      (hk.grow more) prior before valid.normalized (by
        rw [Initial.Derivation.observed_clear _ _ .jsdoc_parameter label _ _ (by decide) (by decide),
          Initial.Derivation.observed_prepend]
        simp [tokens, ht])

theorem parameter_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    parameter src s q ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DocParameterValue src.spec.bytes q.pos.val) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .jsdoc_parameter ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_jsdoc_parameter _ rfl, Full.jsdocParameterReply]
  unfold parameter
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok first =>
    have read : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes
        q.pos.val .normal = .ok (specToken first) := hs.symm
    have bounds := reader.scanned_bounds (x := first) read
    simp only [specScan, trace.Trace.checkpoint, named_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken first).kind = specTokenKind first.kind by rfl]
    by_cases hn : specTokenKind first.kind = .kwThis ∨ specTokenKind first.kind = .kwNew
    case neg =>
      simp only [ite_eq_right hn, hc]
      apply WP.spec_bind (starts_spec src s.mode ctx first hm bounds.2)
      intro yes hy
      rw [← hy]
      cases yes
      · simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      · simp only [↓reduceIte, typed, Std.bind_ok, WP.spec_ok]
        exact typed_spec src s s q ctx q.pos none none "unnamed" [] hm hc h h32 ih
          (.refl h) OptionalNode.none (Nat.le_refl _) (by simp) (by simp) (by simp)
    simp only [ite_eq_left hn, Full.jsdocNamedReply,
      show (specToken first).span.stop = first.span.stop.val by rfl]
    apply WP.spec_bind (reader.scan_doc_spec src first.span.stop .Normal s.mode)
    intro next hi
    simp only [specGoal, ← hm] at hi
    rw [← hi]
    cases next with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok colon =>
      have sepRead : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes
          first.span.stop.val .normal = .ok (specToken colon) := hi.symm
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken colon).kind = specTokenKind colon.kind by rfl,
        show specTokenKind .Colon = .colon by rfl]
      by_cases sep : specTokenKind colon.kind = .colon
      case neg =>
        simp only [ite_eq_right sep, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_left sep, Bool.false_eq_true, ↓reduceIte, hc]
      let id := Full.Node.inContext ctx (specSpan first.span) .identifier (.derived .nil)
      have hd : full.decodeNode src.spec (full.decode src.spec s.nodes.val)
          ⟨first.span, full.project ctx, .Identifier⟩ = some id := by
        rw [full.decodeNode, ite_eq_left bounds]
        rfl
      step with arrow.record_at (x := first) h h32 hd rfl as ⟨r, t, ext, result⟩
      rcases result with ⟨rfl, size⟩ | ⟨p, rfl, rel, tokens⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, size⟩
      step with trace.Trace.push_entries t.log colon ext.2.1 as ⟨r, log, push⟩
      rcases push with ⟨rfl, rfl, size⟩ | ⟨rfl, valid, _, appended⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, Or.inr
          (size ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
      simp only [typed, Std.bind_ok, WP.spec_ok]
      have more := full.Extends.append_log (s := t) valid appended
      have advance : first.span.stop.val ≤ colon.span.stop.val :=
        (reader.scan_valid sepRead).1.1.bounds.1
      have prior : q.pos.val ≤ first.span.stop.val := (reader.scan_valid read).1.1.bounds.1
      have done := typed_spec src s { t with log } q ctx colon.span.stop (some p) (some id)
        (if specTokenKind first.kind = .kwThis then "this" else "new")
        [specToken first, specToken colon] (hm.trans (congrArg specMode ext.1.symm)) hc
        h h32 ih (ext.trans more) (OptionalNode.some (rel.grow more)) (prior.trans advance)
        (by rintro _ he; cases he; exact rel.1.ge.trans advance)
        (by intro bad; contradiction) (by simp [appended, tokens])
      simp only [committed, ← rel.1] at done
      exact done

end seedbed_typescript.parser.driver.jsdoc_parameters
