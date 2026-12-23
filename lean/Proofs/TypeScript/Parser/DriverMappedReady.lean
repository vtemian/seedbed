import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverTypeClose
import Spec.TypeScript.Full.MappedTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_body

open Spec.TypeScript

abbrev input (src : Slice U8) (lead : mapped.Opening) (ctx : Initial.Context) : Full.MappedInput :=
  ⟨specSource src, lead.q.depth.val, Full.driverRules, ctx⟩

abbrev Goal (src : Slice U8) (s : full.Parser) (lead : mapped.Opening)
    (first : Initial.Derivation) (rest : Initial.Reply Full.Node) :=
  Delivers src (lead.q.depth.val + 1) (nodePost src s
    (Full.mappedCover lead.q.pos.val lead.left.stop.val first rest))

abbrev Slot (src : Slice U8) (t : full.Parser) (id : Option full.NodeId) (n : Option Full.Node) :=
  full.resolveOptional (full.decode (specSource src) t.nodes.val) id = some n

structure Ready (src : Slice U8) (s t : full.Parser) (lead : mapped.Opening) (ctx : Initial.Context)
    (pos : Usize) (first : Initial.Derivation) (ro : Option Full.Node) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  modifier : Slot src t lead.readonly ro
  lo : lead.left.start.val ≤ pos.val
  hi : pos.val ≤ (specSource src).length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t u : full.Parser} {lead : mapped.Opening} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {ro : Option Full.Node}
  {key : Key} {param : Full.Node} {«name» markerValue ty : Option Full.Node}
  {body : Body} {tail : Tail}

theorem Ready.advance (a : Ready src s t lead ctx pos first ro) (more : full.Extends t u)
    {stop : Usize} {last : Initial.Derivation} (le : pos.val ≤ stop.val)
    (hi : stop.val ≤ (specSource src).length)
    (ht : u.log.tokens.map specToken = t.log.tokens.map specToken ++ last.tokens) :
    Ready src s u lead ctx stop (first.append last) ro :=
  ⟨a.mode.trans (congrArg specMode more.1.symm), a.context, a.valid, a.wide, a.children,
    a.saved, a.ext.trans more, arrow.optional_grow a.modifier more.2.2.1, a.lo.trans le, hi,
    by simp [ht, a.tokens, Initial.Derivation.append]⟩

theorem Ready.missed (a : Ready src s t lead ctx pos first ro) (more : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : Ready src s u lead ctx pos first ro :=
  ⟨a.mode.trans (congrArg specMode more.1.symm), a.context, a.valid, a.wide, a.children,
    a.saved, a.ext.trans more, arrow.optional_grow a.modifier more.2.2.1, a.lo, a.hi,
    by rw [same, a.tokens]⟩

theorem Slot.grow {id : Option full.NodeId} {v : Option Full.Node}
    (h : Slot src t id v) (more : full.Extends t u) : Slot src u id v :=
  arrow.optional_grow h more.2.2.1

theorem Slot.ofNode {id : full.NodeId} {v : Full.Node}
    (h : full.Means (specSource src) t id v) : Slot src t (some id) (some v) :=
  Option.map_eq_some_iff.mpr ⟨v, h, rfl⟩

theorem goal_hit {α : Type} {v : α} {stop : Nat} {last : Initial.Derivation}
    {cont : α → Nat → Initial.Reply Full.Node} :
    Goal src s lead first (Initial.bindReply (.hit v stop last) cont) =
      Goal src s lead (first.append last) (cont v stop) := by
  unfold Goal
  rw [Full.mappedCover_hit]

theorem goal_none {α : Type} {p : Nat} {cont : Option α → Nat → Initial.Reply Full.Node} :
    Goal src s lead first (Initial.bindReply (Initial.optReply p (.fail .miss)) cont) =
      Goal src s lead first (cont none p) := by
  rw [Initial.optReply, Initial.bindReply_pure]

end seedbed_typescript.parser.driver.mapped_body
