import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.DriverImportToken
import Spec.TypeScript.Full.ClassRun
import Spec.TypeScript.Full.ArrayBindingRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

abbrev calls (src : reader.Input) (lead : Lead) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val

abbrev Related (src : reader.Input) (t : full.Parser) (items : Option full.Items)
    (value : Option (Initial.Items Full.Node)) :=
  full.resolveOptionalItems src.spec (full.decode src.spec t.nodes.val)
    items = some value

abbrev Ident (src : reader.Input) (t : full.Parser) (id : Option full.NodeId)
    (value : Option Full.Node) :=
  full.resolveOptional (full.decode src.spec t.nodes.val) id = some value

def initial (mods : Option (Initial.Items Full.Node)) (kw : Token) :=
  (mods.bind (fun ms => ms.values.head?.map (·.span.start))).getD kw.span.start

structure Started (src : reader.Input) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (mods : Option (Initial.Items Full.Node)) (kw : Token) (pos : Nat)
    (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  start : initial mods kw = lead.start.val
  front : Related src t lead.mods mods
  declared : lead.expression = false → mods = none
  lo : lead.start.val ≤ pos
  hi : pos ≤ src.spec.bytes.length
  tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed

structure Ready (src : reader.Input) (s t : full.Parser) (header : Header) (ctx : Initial.Context)
    (v : Full.ClassLead) (pos : Nat) (first : Initial.Derivation) : Prop
    extends Started src s t header.lead ctx v.mods v.kw pos first where
  expression : v.expression = header.lead.expression
  cut : v.cut = header.lead.q.pos.val
  ident : Ident src t header.name v.name
  params : Related src t header.params (v.params.map Full.Delimited.items)

variable {src : reader.Input} {s t u : full.Parser} {header : Header} {ctx : Initial.Context}
  {v : Full.ClassLead} {pos stop : Nat} {first tr : Initial.Derivation}
  {bases : Option (Initial.Items Full.Node)}
  {lead : Lead} {mods : Option (Initial.Items Full.Node)} {kw : Token}

theorem Ident.grow [src.Fresh] {id : Option full.NodeId} {«name» : Option Full.Node}
    (a : Ident src t id «name») (ext : full.Extends t u) : Ident src u id «name» := by
  cases id with
  | none => exact a
  | some i =>
    obtain ⟨n, rel, rfl⟩ := Option.map_eq_some_iff.mp a
    have ok : full.Means src.spec t i n := rel
    exact Option.map_eq_some_iff.mpr ⟨_, ok.grow ext.2.2.1, rfl⟩

theorem Started.move (h : Started src s t lead ctx mods kw pos first) (more : full.Extends t u)
    (same : u.log.entries = t.log.entries) : Started src s u lead ctx mods kw pos first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.start, full.resolveOptionalItems_grow h.front more.2.2.1,
    h.declared, h.lo, h.hi, by rw [same, h.tokens]⟩

theorem Started.push [src.Fresh] (h : Started src s t lead ctx mods kw pos first) (more : full.Extends t u)
    (advance : pos ≤ stop) (hi : stop ≤ src.spec.bytes.length)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed) :
    Started src s u lead ctx mods kw stop (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.start, full.resolveOptionalItems_grow h.front more.2.2.1,
    h.declared, h.lo.trans advance, hi, by simp [tokens, h.tokens]⟩

theorem Ready.move [src.Fresh] (h : Ready src s t header ctx v pos first) (more : full.Extends t u)
    (same : u.log.entries = t.log.entries) : Ready src s u header ctx v pos first :=
  ⟨h.toStarted.move more same, h.expression, h.cut, h.ident.grow more,
    full.resolveOptionalItems_grow h.params more.2.2.1⟩

theorem Ready.push [src.Fresh] (h : Ready src s t header ctx v pos first) (more : full.Extends t u)
    (advance : pos ≤ stop) (hi : stop ≤ src.spec.bytes.length)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed) :
    Ready src s u header ctx v stop (first.append tr) :=
  ⟨h.toStarted.push more advance hi tokens, h.expression, h.cut, h.ident.grow more,
    full.resolveOptionalItems_grow h.params more.2.2.1⟩

theorem body_context_eq (ctx : Initial.Context) :
    body_context (full.project ctx) = ok (full.project (Full.classScope ctx)) := by
  cases he : ctx.flags.declarationExport <;>
    simp only [body_context, Full.classScope, Initial.Context.enter,
      Initial.ContextFlags.enter, full.project, core.option.Option.is_some, he] <;> rfl

end seedbed_typescript.parser.driver.class_definition
