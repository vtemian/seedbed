import Proofs.TypeScript.Parser.DriverTypeDeclarationHead
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.NamespaceBodyRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_space

open Spec.TypeScript

inductive Parts (src : Source) (t : full.Parser) (pos : Nat) :
    List full.Parsed → List Full.Node → Prop where
  | empty : Parts src t pos [] []
  | add {xs vs} {item : full.Parsed} {v : Full.Node}
      (prior : Parts src t pos xs vs) (same : v.span = specSpan item.span)
      (means : full.Means src t item.id v) (stop : item.span.start.val ≤ pos) :
      Parts src t pos (xs ++ [item]) (vs ++ [v])

theorem Parts.grow {src : Source} {t u : full.Parser} {pos q : Nat} {xs vs}
    (parts : Parts src t pos xs vs) (ext : full.Extends t u) (lo : pos ≤ q) :
    Parts src u q xs vs := by
  induction parts with
  | empty => exact .empty
  | add _ same means stop ih => exact .add ih same (means.grow ext.2.2.1) (stop.trans lo)

structure Ready (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (lead : Token × Full.Node) (names : List Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.lead.q.depth.val
  ext : full.Extends s t
  start : head.lead.Valid (specSource src) s head.lead.q t lead head.lead.pos.val
  parts : Parts (specSource src) t head.pos.val head.names.val names
  size : head.names.val.length ≤ head.pos.val
  lo : head.lead.pos.val ≤ head.pos.val
  hi : head.pos.val ≤ (specSource src).length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

abbrev Goal (src : Slice U8) (s : full.Parser) (head : Head) (reply : Initial.Reply Full.Node) :=
  Delivers src (head.lead.q.depth.val + 1) (nodePost src s reply)

abbrev read (src : Slice U8) (head : Head) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
    {lead : Token × Full.Node} {names : List Full.Node} {first : Initial.Derivation}

theorem Ready.grow (h : Ready src s t head ctx lead names first)
    (more : full.Extends t u) (same : u.log.tokens = t.log.tokens) :
    Ready src s u head ctx lead names first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children,
    h.ext.trans more, h.start.grow more, h.parts.grow more (Nat.le_refl _), h.size,
    h.lo, h.hi, by rw [same, h.tokens]⟩

theorem Ready.add {item : full.Parsed} {v : Full.Node}
    (h : Ready src s t head ctx lead names first) (more : full.Extends t u)
    (rel : full.NodeRel (specSource src) u item v item.span.stop.val)
    (lt : head.pos.val < item.span.stop.val) (hi : item.span.stop.val ≤ (specSource src).length)
    {tr : Initial.Derivation}
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens)
    {xs : alloc.vec.Vec full.Parsed} (eq : xs.val = head.names.val ++ [item]) :
    Ready src s u {head with names := xs, pos := item.span.stop} ctx lead
      (names ++ [v]) (first.append tr) := by
  refine ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width,
    h.children, h.ext.trans more, h.start.grow more, ?_, ?_, h.lo.trans lt.le,
    hi, by simp [seen, h.tokens, Initial.Derivation.append]⟩
  · have limits := rel.2.2.bounds
    rw [rel.2.1] at limits
    change Parts _ _ _ xs.val _
    rw [eq]
    exact .add (h.parts.grow more lt.le) rel.2.1 rel.2.2 limits.1
  · change xs.val.length ≤ item.span.stop.val
    rw [eq, List.length_append, List.length_singleton]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h.size lt)

theorem node_eq (ctx : full.Context) (ns : Bool) (start : Usize) (id : full.NodeId)
    (child : full.Parsed) (nested : Bool) :
    node (ctx, ns) start id child nested =
      ok ⟨⟨start, child.span.stop⟩, ctx,
        .ModuleDeclaration id (some child.id) ns nested false⟩ := rfl

theorem node_decoded (head : Head) (hc : head.lead.q.context = full.project ctx)
    (t : full.Parser) (id : full.NodeId) (item : Full.Node)
    (nameHeld : full.Means (specSource src) t id item) (child : full.Parsed) (body : Full.Node)
    (held : full.NodeRel (specSource src) t child body child.span.stop.val)
    (start : Usize) (lo : start.val ≤ child.span.stop.val) (nested : Bool) :
    full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      ⟨⟨start, child.span.stop⟩, head.lead.q.context,
        .ModuleDeclaration id (some child.id) head.ns nested false⟩ =
      some (Full.Node.moduleNode ⟨start.val, body.span.stop⟩
        { Full.Flags.ofContext ctx with namespaceKeyword := head.ns, nestedNamespace := nested } item (some body)) := by
  obtain ⟨_, same, bodyHeld⟩ := held
  have limits := bodyHeld.bounds
  rw [same] at limits
  unfold full.Means at bodyHeld nameHeld
  rw [full.decodeNode, ite_eq_left ⟨lo, limits.2⟩]
  simp [hc, nameHeld, full.resolveOptional, bodyHeld, Full.Node.moduleNode, same]
  rfl

end seedbed_typescript.parser.driver.named_space
