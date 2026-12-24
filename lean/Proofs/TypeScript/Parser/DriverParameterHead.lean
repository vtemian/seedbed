import Proofs.TypeScript.Parser.DriverBindingWrap
import Proofs.TypeScript.Parser.DriverParameterFront
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ParameterBindingRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript
open binding_element (OptionalNode)

abbrev read (src : reader.Input) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth

abbrev result (src : reader.Input) (s : full.Parser) (mods : Option (Initial.Items Full.Node))
    (first : Initial.Derivation) (body : Initial.Reply Full.Node) : Post :=
  nodePost src s (Initial.prependReply first (Full.parameterBindingReply mods body))

theorem result_prepend (src : reader.Input) (s : full.Parser) (mods : Option (Initial.Items Full.Node))
    (first tr : Initial.Derivation) (body : Initial.Reply Full.Node) :
    result src s mods first (Initial.prependReply tr body) =
      result src s mods (first.append tr) body := by
  simp only [result, Full.parameterBindingReply_prepend, Full.prependReply_append]

variable {src : Source} {s t u : full.Parser} {ctx : Initial.Context}
  {mods : Option (Initial.Items Full.Node)} {dots marker : Option Full.Node}
  {base : Prefix} {head : Head} {binding : Full.Node}

theorem front_advance {front : parameter.Front} {pos stop : Nat}
    (valid : parameter.Front.Valid src s t front mods pos) (more : full.Extends t u)
    (le : pos ≤ stop) : parameter.Front.Valid src s u front mods stop := by
  have kept := valid.grow more.2.2.1
  refine ⟨kept.1, kept.2.1, ?_⟩
  intro v eq
  have first := kept.2.2 v eq
  exact ⟨first.1, first.2.trans le⟩

structure Prefix.Valid (src : Source) (s t : full.Parser) (base : Prefix) (ctx : Initial.Context)
    (mods : Option (Initial.Items Full.Node)) (dots : Option Full.Node) : Prop where
  context : base.q.context = full.project ctx
  front : parameter.Front.Valid src s t base.front mods base.q.pos.val
  rest : OptionalNode src t base.dots dots
  lo : ∀ v, dots = some v → v.span.start ≤ base.q.pos.val
  hi : base.q.pos.val ≤ src.length

theorem Prefix.Valid.grow (valid : base.Valid src s t ctx mods dots) (more : full.Extends t u) :
    base.Valid src s u ctx mods dots :=
  ⟨valid.context, valid.front.grow more.2.2.1, valid.rest.grow more, valid.lo, valid.hi⟩

structure Head.Valid (src : Source) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (mods : Option (Initial.Items Full.Node)) (dots : Option Full.Node) (binding : Full.Node)
    (marker : Option Full.Node) : Prop where
  context : head.q.context = full.project ctx
  front : parameter.Front.Valid src s t head.front mods head.q.pos.val
  rest : OptionalNode src t head.dots dots
  nameRel : full.NodeRel src t head.«name» binding head.«name».span.stop.val
  questionRel : OptionalNode src t head.question marker
  lo : (dots.getD binding).span.start ≤ head.q.pos.val
  hi : head.q.pos.val ≤ src.length

theorem Prefix.Valid.named {p : full.Parsed} (valid : base.Valid src s t ctx mods dots)
    (rel : full.NodeRel src t p binding p.span.stop.val)
    (le : base.q.pos.val ≤ p.span.stop.val) (h : t.log.Valid) :
    Head.Valid src s t ⟨base.front, { base.q with pos := p.span.stop }, base.dots, p, none⟩
      ctx mods dots binding none := by
  have bounds := rel.2.2.bounds
  rw [rel.2.1] at bounds
  refine ⟨valid.context, front_advance valid.front (.refl h) le, valid.rest, rel,
    OptionalNode.none, ?_, bounds.2⟩
  cases dots with
  | none =>
    change binding.span.start ≤ p.span.stop.val
    rw [rel.2.1]
    exact bounds.1
  | some rest => exact (valid.lo rest rfl).trans le

theorem Head.Valid.advance (valid : head.Valid src s t ctx mods dots binding marker)
    (more : full.Extends t u) {stop : Usize} (le : head.q.pos.val ≤ stop.val)
    (hi : stop.val ≤ src.length) :
    Head.Valid src s u { head with q := { head.q with pos := stop } } ctx mods dots binding marker :=
  ⟨valid.context, front_advance valid.front more le, valid.rest.grow more,
    valid.nameRel.grow more, valid.questionRel.grow more, valid.lo.trans le, hi⟩

theorem Head.Valid.grow (valid : head.Valid src s t ctx mods dots binding marker)
    (more : full.Extends t u) : head.Valid src s u ctx mods dots binding marker :=
  valid.advance more (stop := head.q.pos) (Nat.le_refl _) valid.hi

end seedbed_typescript.parser.driver.parameter_binding
