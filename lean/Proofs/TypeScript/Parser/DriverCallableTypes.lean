import Proofs.TypeScript.Parser.DriverCallablePrefixed
import Spec.TypeScript.Full.FunctionTypeRun
import Spec.TypeScript.Full.ParameterListRun
import Spec.TypeScript.Full.ConstructorTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

structure TypeCases (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (answer : Initial.Reply Full.Delimited → Initial.Reply Full.Node) : Prop where
  failure : ∀ why : Initial.Failure, why ≠ .miss → answer (.fail why) = .fail why
  miss : ∀ u, full.Extends t u → u.log.entries = t.log.entries →
    after_types src u head (.Err (.Parse .Miss)) ⦃ next out =>
      Delivers src (head.lead.q.depth.val + 1) (cursorPost src head.lead.q.pos.val s (answer (.fail .miss))) next out ⦄
  hit : ∀ u span items v stop tr, full.Extends t u →
    full.DelimitedRel src.spec u span items v stop →
    Full.Read.run (Full.incremental Full.driverRules) src.spec head.lead.q.depth.val
      .type_parameters ctx head.anchor.val = .hit v stop tr →
    trace.view u.log.entries = trace.view t.log.entries ++ tr.observed →
    after_types src u head (.Ok (.Delimited span items)) ⦃ next out =>
      Delivers src (head.lead.q.depth.val + 1) (cursorPost src head.lead.q.pos.val s (answer (.hit v stop tr))) next out ⦄

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {answer : Initial.Reply Full.Delimited → Initial.Reply Full.Node}

theorem after_types_spec [src.Fresh] (ready : TypeCases src s t head ctx answer) (u : full.Parser)
    (r : Reply) (h : s.log.Valid) (saved : head.lead.saved = s.log.live) (ext : full.Extends s t)
    (post : dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
      (Full.Read.run (Full.incremental Full.driverRules) src.spec head.lead.q.depth.val
        .type_parameters ctx head.anchor.val)) :
    after_types src u head r ⦃ next out => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src head.lead.q.pos.val s (answer (Full.Read.run (Full.incremental Full.driverRules)
        src.spec head.lead.q.depth.val .type_parameters ctx head.anchor.val))) next out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_types, saved]
      exact cursor_pending_spec h grow (by
        rw [reply.2, ready.failure (.pending (rule.decode target)) (by simp)])
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        exact ready.miss u more reply.1
      all_goals
        simp only [after_types, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      case Exhausted =>
        rw [reply, ready.failure .exhausted (by simp)]
        rfl
      case SyntaxError pos =>
        rw [reply, ready.failure (.syntaxError pos.val) (by simp)]
        rfl
      case Lexical err =>
        rw [reply, ready.failure (.lexical (specLexError err)) (by simp)]
        rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := reply
    rw [hit]
    exact ready.hit u span items v stop tr more rel hit seen

theorem types_spec [src.Fresh] (ready : TypeCases src s t head ctx answer) (hm : ctx.mode = specMode t.mode)
    (hc : head.lead.q.context = full.project ctx) (h : s.log.Valid)
    (ih : Children src head.lead.q.depth.val) (saved : head.lead.saved = s.log.live)
    (ext : full.Extends s t) :
    types head ⦃ next => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src head.lead.q.pos.val s (answer (Full.Read.run (Full.incremental Full.driverRules)
        src.spec head.lead.q.depth.val .type_parameters ctx head.anchor.val))) next t ⦄ := by
  rw [types, WP.spec_ok]
  let q := { head.lead.q with pos := head.anchor }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Delimited .TypeParameters) ctx rfl hm hc ext.2.1)
  intro r u post
  simp only [driver.resume, resume]
  exact after_types_spec ready u r h saved ext post

private theorem generic_progress {src : Full.Read.Input} {d pos stop : Nat} {ctx : Initial.Context}
    {v : Full.Delimited} {tr : Initial.Derivation}
    (hit : Full.Read.run (Full.incremental Full.driverRules) src d .type_parameters ctx pos =
      .hit v stop tr) : pos ≤ stop := by
  have le : pos ≤ src.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      rw [Full.run_incremental_type_parameters d rfl, Full.typeParameterListReply,
        Full.enclosedReply] at hit
      cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | error => rw [hs] at hit; cases hit
      | ok =>
        have bounds := (reader.scan_valid hs).1.1.bounds
        exact bounds.1.trans bounds.2
  exact (Full.Read.incremental_progress (r := .type_parameters) rfl le hit).1.le

theorem function_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (lookMiss : ∀ u, full.Extends s u → u.log.entries = s.log.entries →
      look src u ⟨q, s.log.live⟩ ⦃ next out => Delivers src (q.depth.val + 1)
        (cursorPost src q.pos.val s (Full.functionAfterLook src.spec ctx q.pos.val
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
          (Full.functionTypeIssue src.spec ctx q.pos.val
            (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val))))
        next out ⦄) :
    function s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .function_type ctx q.pos.val)) next s ⦄ := by
  let lead : Lead := ⟨q, s.log.live⟩
  let head : Head := ⟨lead, .Function, q.pos, q.pos, none⟩
  let call := Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
  have ready : TypeCases src s s head ctx (Full.functionAfterTypes src.spec ctx
      q.pos.val call) := by
    refine ⟨?_, ?_, ?_⟩
    · intro why ne
      cases why <;> first | rfl | contradiction
    · simp [head, after_types]
      exact lookMiss
    intro u span items v stop tr more rel hit seen
    have mode := hm.trans (congrArg specMode more.1.symm)
    have valid := Head.Valid.generic (lead := lead) hc rel
      ((generic_progress hit).trans rel.cursor.le)
    rw [rel.cursor]
    simp [head, after_types]
    exact prefixed_spec src s u ⟨lead, .Function, span.start, span.stop, some items⟩ ctx
      .function (some v) span.stop tr mode h h32 ih rfl more valid rfl seen
  rw [Full.run_incremental_function_type _ rfl, Full.functionTypeReply]
  simp only [function, trace.Trace.checkpoint, Std.bind_ok]
  exact types_spec ready hm hc h ih rfl (.refl h)

theorem constructor_types_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (id : Option full.NodeId) (start : Usize)
    (modifier : Option Token) (kw : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (site : Origin.Rel src.spec t ctx (.Constructor id)
      (.construct modifier (specToken kw)))
    (hs : start.val = (modifier.getD (specToken kw)).span.start)
    (lower : q.pos.val ≤ kw.span.stop.val)
    (lo : start.val ≤ kw.span.stop.val) (hi : kw.span.stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare (modifier.toList) ++ Full.HintReport.bare [specToken kw]) :
    types ⟨⟨q, s.log.live⟩, .Constructor id, start, kw.span.stop, none⟩ ⦃ next =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (Full.constructorAfterTypes
        src.spec ctx q.pos.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
        modifier (specToken kw)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .type_parameters ctx kw.span.stop.val))) next t ⦄ := by
  let lead : Lead := ⟨q, s.log.live⟩
  let head : Head := ⟨lead, .Constructor id, start, kw.span.stop, none⟩
  let call := Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
  let origin := Full.CallableOrigin.construct modifier (specToken kw)
  have ready : TypeCases src s t head ctx (Full.constructorAfterTypes src.spec ctx
      q.pos.val call modifier (specToken kw)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro why ne
      cases why <;> first | rfl | contradiction
    · intro u more tokens
      have mode := hm.trans (congrArg specMode more.1.symm)
      have valid : head.Valid src.spec u ctx origin none kw.span.stop.val :=
        Head.Valid.construct (lead := lead) hc (site.grow more.2.2.1) rfl rfl hs lo lower
      simp [head, after_types]
      exact prefixed_spec src s u head ctx origin none kw.span.stop
        ⟨modifier.toList ++ [specToken kw], []⟩ mode h h32 ih rfl (ext.trans more) valid rfl
        (by simp [tokens, ht])
    intro u span items v stop tr more rel hit seen
    have mode := hm.trans (congrArg specMode more.1.symm)
    have progress := Full.Read.incremental_progress (r := .type_parameters) rfl hi hit
    let next : Head := { head with types := some items }
    have valid : next.Valid src.spec u ctx origin (some v) span.stop.val :=
      Head.Valid.construct (lead := lead) hc (site.grow more.2.2.1)
        (Option.map_eq_some_iff.mpr ⟨v.items, rel.inner.2, rfl⟩) rfl hs
        (lo.trans (progress.1.le.trans rel.cursor.le)) (lower.trans (progress.1.le.trans rel.cursor.le))
    rw [rel.cursor]
    simp [head, after_types]
    exact prefixed_spec src s u next ctx origin (some v) span.stop
      ⟨modifier.toList ++ specToken kw :: tr.tokens, tr.marks⟩ mode h h32 ih rfl (ext.trans more)
      valid rfl (by simp [seen, ht, Initial.Derivation.observed_prepend])
  exact types_spec ready hm hc h ih rfl ext

end seedbed_typescript.parser.driver.callable
