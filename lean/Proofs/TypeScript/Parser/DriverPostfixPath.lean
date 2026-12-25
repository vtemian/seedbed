import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverPostfixRoute
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix

open Spec.TypeScript

structure Path where
  src : reader.Input
  [fresh : src.Fresh]
  s : full.Parser
  head : Head
  ctx : Initial.Context
  left : full.Parsed
  stop : Usize
  value : Full.Node
  first : Initial.Derivation
  fuel : Nat
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.inner.depth.val
  mode : ctx.mode = specMode s.mode
  context : head.inner.context = full.project ctx
  saved : head.saved = s.log.live
  enough : src.spec.bytes.length - stop.val < fuel + 1

attribute [instance] Path.fresh

namespace Path

abbrev source (p : Path) := p.src.spec
abbrev depth (p : Path) := p.head.inner.depth.val
abbrev cursor (p : Path) := p.stop.val
abbrev item (p : Path) : driver.cursor.Read := ⟨p.left, p.stop⟩
abbrev input (p : Path) : Prefix := ⟨p.head, p.left⟩
abbrev read (p : Path) := Full.Read.run (Full.incremental Full.driverRules) p.source p.depth

structure Ready (p : Path) (t : full.Parser) : Prop where
  ext : full.Extends p.s t
  parsed : p.item.Valid p.source p.head.inner.pos.val t p.value p.cursor
  tokens : trace.view t.log.entries = trace.view p.s.log.entries ++ p.first.observed

variable {p : Path} {t u : full.Parser}

theorem Ready.rel (h : p.Ready t) : full.NodeRel p.source t p.left p.value p.left.span.stop.val :=
  h.parsed.node_rel

theorem Ready.bounds (h : p.Ready t) :
    p.left.span.start.val ≤ p.cursor ∧ p.cursor ≤ p.source.length := by
  have limits := h.rel.2.2.bounds
  rw [h.rel.2.1] at limits
  exact ⟨limits.1.trans h.parsed.gap, h.parsed.bound⟩

theorem Ready.mode (h : p.Ready t) : p.ctx.mode = specMode t.mode :=
  p.mode.trans (congrArg specMode h.ext.1.symm)

def finish (p : Path) : Initial.Reply Full.TypeSuffix → Initial.Reply Full.Node
  | .fail .miss => .hit p.value p.cursor {}
  | .fail why => .fail why
  | .hit g q tr =>
    if q ≤ p.cursor then .fail .noProgress
    else Initial.prependReply tr
      (Full.postfixRest p.source p.ctx p.read (g.build p.ctx p.value) q p.fuel)

abbrev output (p : Path) (answer : Initial.Reply Full.TypeSuffix) :=
  Initial.prependReply p.first (p.finish answer)

abbrev sends (p : Path) (answer : Initial.Reply Full.TypeSuffix) (next : Step) (t : full.Parser) :=
  Delivers p.src (p.depth + 1) (cursorPost p.src p.head.inner.pos.val p.s (p.output answer)) next t

theorem Ready.close (h : p.Ready t) :
    (do let next ← driver.cursor.done p.item; ok (next, t)) ⦃ next u =>
      p.sends (.fail .miss) next u ⦄ := by
  apply WP.spec_bind h.parsed.done_spec
  rintro next ⟨x, rfl, rel⟩
  rw [WP.spec_ok]
  apply Delivers.done
  refine ⟨h.ext, p.value, p.cursor, p.first.append {}, rfl, rel, ?_⟩
  simp [h.tokens]

def Recur (p : Path) : Prop :=
  ∀ (u : full.Parser) (item : full.Parsed) (node : Full.Node) (tr : Initial.Derivation),
    full.Extends p.s u →
    driver.cursor.Read.Valid p.source p.head.inner.pos.val u ⟨item, item.span.stop⟩ node item.span.stop.val →
    trace.view u.log.entries = trace.view p.s.log.entries ++ tr.observed →
    p.source.length - item.span.stop.val < p.fuel →
    tail p.src u p.head ⟨item, item.span.stop⟩ ⦃ next out => Delivers p.src (p.depth + 1) (cursorPost p.src p.head.inner.pos.val p.s
      (Initial.prependReply tr (Full.postfixRest p.source p.ctx p.read node
        item.span.stop.val p.fuel))) next out ⦄

def advance (p : Path)
    (action : Result (core.result.Result full.Parsed error.ParseError × full.Parser)) :
    Result (Step × full.Parser) := do
  let (r, u) ← action
  match r with
  | .Ok item => tail p.src u p.head ⟨item, item.span.stop⟩
  | .Err e =>
    let next ← failed e
    ok (next, u)

end Path
end seedbed_typescript.parser.driver.type_postfix
