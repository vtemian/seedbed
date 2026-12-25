import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverParenPublish
import Spec.TypeScript.Full.ClassFieldRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_field

open Spec.TypeScript

abbrev read (src : reader.Input) (head : Head) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val

abbrev Opt (src : reader.Input) (t : full.Parser) (id : Option full.NodeId) (v : Option Full.Node) :=
  full.resolveOptional (full.decode src.spec t.nodes.val) id = some v

structure Ready (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (id : Full.Node) (bang ty : Option Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.q.depth.val
  saved : head.saved = s.log.live
  ext : full.Extends s t
  binding : full.NodeRel src.spec t head.binding id head.binding.span.stop.val
  marker : Opt src t head.bang bang
  annotation : Opt src t head.ty ty
  lo : head.binding.span.start.val ≤ head.q.pos.val
  hi : head.q.pos.val ≤ src.spec.bytes.length
  tokens : seedbed_typescript.trace.view t.log.entries = seedbed_typescript.trace.view s.log.entries ++ first.observed

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {id : Full.Node} {bang ty : Option Full.Node} {first : Initial.Derivation}

def Phase.target : Phase → rule.NodeRule
  | .Bang => .DefiniteAssignment
  | .Annotation => .Annotation
  | .Initializer => .Initializer

def Phase.scope (ctx : Initial.Context) : Phase → Initial.Context
  | .Initializer => ctx.enter .fieldInitializer
  | .Bang | .Annotation => ctx

def Phase.input (q : full.Request) : Phase → full.Request
  | .Initializer => {q with context := {q.context with
      yield_context := false, await_context := false, allow_in := true}}
  | .Bang | .Annotation => q

def request (head : Head) (phase : Phase) : Step :=
  .Call (.Node phase.target) (phase.input head.q) (.Classes (.Field head phase))

theorem field_eq (head : Head) (phase : Phase) : field head phase = ok (request head phase) := by
  cases phase <;> simp only [field, child, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;> rfl

def moved (head : Head) (stop : Usize) : Head := { head with q := { head.q with pos := stop } }

theorem Ready.move [src.Fresh] (h : Ready src s t head ctx id bang ty first) (more : full.Extends t u)
    {stop : Usize} (lo : head.q.pos.val ≤ stop.val) (hi : stop.val ≤ src.spec.bytes.length)
    {tr : Initial.Derivation} (tokens : seedbed_typescript.trace.view u.log.entries = seedbed_typescript.trace.view t.log.entries ++ tr.observed) :
    Ready src s u (moved head stop) ctx id bang ty (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.binding.grow more, arrow.optional_grow h.marker more.2.2.1,
    arrow.optional_grow h.annotation more.2.2.1, h.lo.trans lo, hi,
    by simp [tokens, h.tokens]⟩

theorem Ready.field_spec [src.Fresh] (h : Ready src s t head ctx id bang ty first) (phase : Phase)
    (next : Option Full.Node → Nat → Initial.Reply Full.Node)
    (cont : ∀ (u : full.Parser) (stop : Usize) (i : Option full.NodeId) (v : Option Full.Node)
      (trace : Initial.Derivation), Ready src s u (moved head stop) ctx id bang ty trace →
      Opt src u i v → advance src u (moved head stop) phase i ⦃ k out =>
        Delivers src (head.q.depth.val + 1) (nodePost src s
          (Initial.prependReply trace (next v stop.val))) k out ⦄) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Initial.bindReply (Initial.optReply head.q.pos.val
        (nodeRun src.spec head.q.depth.val phase.target (phase.scope ctx) head.q.pos.val)) next)))
        (request head phase) t := by
  have mode : (phase.scope ctx).mode = specMode t.mode := by cases phase <;> exact h.mode
  have context : (phase.input head.q).context = full.project (phase.scope ctx) := by
    cases phase <;> simp only [Phase.input, Phase.scope, h.context]; rfl
  have pos : (phase.input head.q).pos = head.q.pos := by cases phase <;> rfl
  have dep : (phase.input head.q).depth = head.q.depth := by cases phase <;> rfl
  have children : Children src (phase.input head.q).depth.val := by rw [dep]; exact h.children
  apply Delivers.call (by rw [dep]; exact Nat.lt_succ_self _)
    (children.cursorNode
      (q := phase.input head.q) phase.target (by cases phase <;> rfl)
        mode context h.ext.2.1)
  intro r u post
  unfold cursorPost at post
  rw [pos, dep] at post
  change dispatch.StagePost (dispatch.CursorValue src.spec head.q.pos.val) t r u
    (nodeRun src.spec head.q.depth.val phase.target (phase.scope ctx) head.q.pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_class, after_field, h.saved]
      exact pending_spec h.log grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_class, after_field]
      case Miss =>
        simp only [reply.2, Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
        exact cont u head.q.pos none none (first.append {})
          (h.move more (Nat.le_refl _) h.hi (by simp [reply.1])) rfl
      all_goals
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := reply
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (nodeRun_le hit)
    simp only [resume, resume_class, after_field, unpacked, Std.bind_ok, hit, valid.end_eq,
      Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
    exact cont u item.stop (some item.node.id) (some v) (first.append tr)
      (h.move more (valid.lo.trans valid.gap) valid.bound tokens)
      (Option.map_eq_some_iff.mpr ⟨v, valid.node_rel.2.2, rfl⟩)

end seedbed_typescript.parser.driver.class_field
