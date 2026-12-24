import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.AccessRun
import Spec.TypeScript.Full.OptionalChainRun
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member

open Spec.TypeScript

def Owner.site : Owner → Full.AccessSite
  | .Member => .member
  | .Left => .left

structure Path where
  src : Slice U8
  s : full.Parser
  head : Head
  ctx : Initial.Context
  left : full.Parsed
  value : Full.Node
  first : Initial.Derivation
  fuel : Nat
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.inner.depth.val
  mode : ctx.mode = specMode s.mode
  context : head.inner.context = full.project ctx
  saved : head.saved = s.log.live
  enough : (specSource src).length - left.span.stop.val < fuel + 1

namespace Path

abbrev source (p : Path) := specSource p.src
abbrev depth (p : Path) := p.head.inner.depth.val
abbrev site (p : Path) := p.head.owner.site
abbrev cursor (p : Path) := p.left.span.stop.val
abbrev input (p : Path) : Prefix := ⟨p.head, p.left⟩
abbrev child (p : Path) : full.Request := { p.head.inner with pos := p.left.span.stop }
abbrev read (p : Path) := Initial.run (Full.incremental Full.driverRules) p.source p.depth

structure Ready (p : Path) (t : full.Parser) : Prop where
  ext : full.Extends p.s t
  rel : full.NodeRel p.source t p.left p.value p.cursor
  tokens : t.log.tokens.map specToken = p.s.log.tokens.map specToken ++ p.first.tokens

variable {p : Path} {t u : full.Parser}

theorem Ready.move (h : p.Ready t) (grow : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : p.Ready u :=
  ⟨h.ext.trans grow, h.rel.grow grow, by rw [same, h.tokens]⟩

theorem Ready.bounds (h : p.Ready t) :
    p.left.span.start.val ≤ p.cursor ∧ p.cursor ≤ p.source.length := by
  have limits := h.rel.2.2.bounds
  rw [h.rel.2.1] at limits
  exact limits

theorem Ready.mode (h : p.Ready t) : p.ctx.mode = specMode t.mode :=
  p.mode.trans (congrArg specMode h.ext.1.symm)

def finish (p : Path) : Initial.Reply Full.AccessGroup → Initial.Reply Full.Node
  | .fail .miss => .hit p.value p.cursor {}
  | .fail why => .fail why
  | .hit g q tr =>
    if q ≤ p.cursor then .fail .noProgress
    else Initial.prependReply tr
      (Full.accessRest p.source p.ctx p.site p.read (Full.applyGroup p.ctx p.value g) q p.fuel)

abbrev output (p : Path) (answer : Initial.Reply Full.AccessGroup) :=
  Initial.prependReply p.first (p.finish answer)

abbrev sends (p : Path) (answer : Initial.Reply Full.AccessGroup) (next : Step) (t : full.Parser) :=
  Delivers p.src (p.depth + 1) (nodePost p.src p.s (p.output answer)) next t

theorem Ready.close (h : p.Ready t) : p.sends (.fail .miss) (.Done (.Ok (.Node p.left))) t := by
  apply Delivers.done
  refine ⟨h.ext, p.value, p.cursor, p.first.append {}, rfl, ⟨p.left, rfl, h.rel⟩, ?_⟩
  simp [Initial.Derivation.append, h.tokens]

theorem Ready.runChild (h : p.Ready t) (k : rule.Rule)
    (hc : EntryContext p.source t (rule.decode k) p.child.context p.ctx) :
    enter p.src t p.child k ⦃ next u => Delivers p.src p.depth
      (relatedPost (EntryRel p.source p.cursor (rule.decode k)) t
        (p.read (rule.decode k) p.ctx p.cursor)) next u ⦄ :=
  p.children t p.child k p.ctx rfl h.mode hc h.ext.2.1

def Recur (p : Path) : Prop :=
  ∀ (u : full.Parser) (item : full.Parsed) (node : Full.Node) (tr : Initial.Derivation),
    full.Extends p.s u → full.NodeRel p.source u item node item.span.stop.val →
    u.log.tokens.map specToken = p.s.log.tokens.map specToken ++ tr.tokens →
    p.source.length - item.span.stop.val < p.fuel →
    tail p.src u ⟨p.head, item⟩ ⦃ next out => Delivers p.src (p.depth + 1) (nodePost p.src p.s
      (Initial.prependReply tr (Full.accessRest p.source p.ctx p.site p.read node
        item.span.stop.val p.fuel))) next out ⦄

end Path
end seedbed_typescript.parser.driver.member
