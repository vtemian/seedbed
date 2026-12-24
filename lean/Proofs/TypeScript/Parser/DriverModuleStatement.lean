import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.FullCheckedStop
import Spec.TypeScript.Full.ModuleStopRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_statement

open Spec.TypeScript


theorem scope_eq (ctx : Initial.Context) (exported : Bool) :
    scope (full.project ctx) exported = ok (full.project (Full.moduleScope ctx exported)) := by
  cases exported <;> rfl

theorem scope_mode (ctx : Initial.Context) (exported : Bool) :
    (Full.moduleScope ctx exported).mode = ctx.mode := by
  cases exported <;> rfl

abbrev calls (src : Slice U8) (q : full.Request) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val

abbrev delivers (src : Slice U8) (s : full.Parser) (q : full.Request)
    (a : Initial.Reply Full.Node) := Delivers src (q.depth.val + 1) (nodePost src s a)

structure Ready (src : Slice U8) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (pos : Usize) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  lo : lead.start.val ≤ pos.val
  hi : pos.val ≤ (specSource src).length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos stop : Usize} {first tr : Initial.Derivation}

theorem Ready.push (h : Ready src s t lead ctx pos first) (more : full.Extends t u)
    (advance : pos.val ≤ stop.val) (bound : stop.val ≤ (specSource src).length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u lead ctx stop (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.lo.trans advance, bound, by simp [tokens, h.tokens, Initial.Derivation.append]⟩

theorem Ready.move (h : Ready src s t lead ctx pos first) (more : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : Ready src s u lead ctx pos first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.lo, h.hi, by rw [same, h.tokens]⟩

theorem rollback_spec {depth : Nat} (h : s.log.Valid) (ext : full.Extends s t) :
    rollback t s.log.live ⦃ next u => Delivers src depth (nodePost src s (.fail .miss)) next u ⦄ := by
  unfold rollback
  apply WP.spec_bind (trace.Trace.rollback h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩

def Projects (src : Source) (t : full.Parser) (ctx : Initial.Context) (start : Usize)
    (kind : full.Kind) (build : Nat → Full.Node) : Prop :=
  ∀ (u : full.Parser) (stop : Usize), full.Extends t u →
    start.val ≤ stop.val → stop.val ≤ src.length →
    full.decodeNode src (full.decode src u.nodes.val)
      ⟨⟨start, stop⟩, full.project ctx, kind⟩ = some (build stop.val) ∧
    (build stop.val).span = ⟨start.val, stop.val⟩

theorem finish_spec (h : Ready src s t lead ctx pos first) (exported : Bool)
    {kind : full.Kind} {build : Nat → Full.Node}
    (valid : Projects (specSource src) t ctx lead.start kind build) :
    finish src t (lead, exported) kind pos ⦃ next u => delivers src s lead.q
      (Initial.prependReply first (Full.moduleFinish (specSource src) (Full.moduleScope ctx exported)
        pos.val lead.q.depth.val build)) next u ⦄ := by
  let c := Full.moduleScope ctx exported
  let q : full.Request := ⟨pos, lead.q.depth, full.project c⟩
  change (do
    let context ← scope lead.q.context exported
    let (r, u) ← jump.checked_stop src t ⟨pos, lead.q.depth, context⟩
    match r with
    | .Ok stop => publish u ⟨⟨lead.start, stop⟩, lead.q.context, kind⟩
    | .Err e => do
      let failure ← failed e
      ok (failure, u)) ⦃ next u => delivers src s lead.q
        (Initial.prependReply first (Full.moduleFinish (specSource src) (Full.moduleScope ctx exported)
          pos.val lead.q.depth.val build)) next u ⦄
  rw [h.context, scope_eq, Std.bind_ok, Full.moduleFinish]
  apply WP.spec_bind (jump.checked_stop_spec src t q c
    ((scope_mode ctx exported).trans h.mode) rfl h.ext.2.1 h.hi)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.checkedStopReply_committed post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      simp only [q, c] at post
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
    obtain ⟨hd, span⟩ := valid u ending more (h.lo.trans limits.1) limits.2
    simp only [q, c] at hit
    rw [hit]
    apply WP.spec_mono (publish_spec grow.2.1 h.width hd span)
    rintro ⟨next, final⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩, ?_⟩
    simp [log, seen, h.tokens, Initial.Derivation.append]

end seedbed_typescript.parser.driver.module_statement
