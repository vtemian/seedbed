import Proofs.TypeScript.Parser.DriverOptionalStart
import Spec.TypeScript.Full.OptionalProgress
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

structure State where
  src : reader.Input
  [fresh : src.Fresh]
  s : full.Parser
  ctx : Initial.Context
  depth : Usize
  mode : ctx.mode = specMode s.mode
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src depth.val

attribute [instance] State.fresh

namespace State

abbrev source (p : State) := p.src.spec
abbrev read (p : State) := Full.Read.run (Full.incremental Full.driverRules) p.source p.depth.val
abbrev q (p : State) (pos : Usize) : full.Request := ⟨pos, p.depth, full.project p.ctx⟩
abbrev post (p : State) := relatedPost (dispatch.ChainValue p.source) p.s
abbrev sends (p : State) (a : Initial.Reply (Initial.Chain Full.Node)) :=
  Delivers p.src (p.depth.val + 1) (p.post a)

structure Ready (p : State) (t : full.Parser) (c : full.Chain) (v : Initial.Chain Full.Node)
    (tr : Initial.Derivation) : Prop where
  ext : full.Extends p.s t
  rel : full.ChainRel p.source t c v c.stop.val
  bound : c.stop.val ≤ p.source.length
  tokens : trace.view t.log.entries = trace.view p.s.log.entries ++ tr.observed

abbrev answer (p : State) (c : full.Chain) (v : Initial.Chain Full.Node) (tr : Initial.Derivation)
    (fuel : Nat) :=
  Initial.prependReply tr (Full.chainRest p.source p.ctx p.read v c.stop.val fuel)

def Recur (p : State) (fuel : Nat) : Prop :=
  ∀ {t c v tr}, p.Ready t c v tr → p.source.length - c.stop.val < fuel →
    next (p.q c.stop) p.s.log.live c ⦃ k => p.sends (p.answer c v tr fuel) k t ⦄

variable {p : State} {t u : full.Parser} {c : full.Chain} {v : Initial.Chain Full.Node}
  {tr : Initial.Derivation}

theorem Ready.move (h : p.Ready t c v tr) (more : full.Extends t u)
    (same : u.log.entries = t.log.entries) : p.Ready u c v tr :=
  ⟨h.ext.trans more, ⟨h.rel.question.grow more.2.2.1, h.rel.first.grow more.2.2.1,
    h.rel.rest.grow more.2.2.1, rfl⟩, h.bound, by rw [same, h.tokens]⟩

end State

structure Loop where
  p : State
  t : full.Parser
  c : full.Chain
  v : Initial.Chain Full.Node
  first : Initial.Derivation
  fuel : Nat
  ready : p.Ready t c v first
  room : p.source.length - c.stop.val < fuel + 1
  recur : p.Recur fuel

namespace Loop

abbrev step (l : Loop) := Full.optionalContinuation l.p.source l.p.ctx l.p.read l.c.stop.val
abbrev answer (l : Loop) := l.p.answer l.c l.v l.first (l.fuel + 1)
abbrev post (l : Loop) := l.p.post l.answer
abbrev sends (l : Loop) := l.p.sends l.answer

def plan (l : Loop) (u : full.Parser) (pos : Usize) (phase : Phase) (ext : full.Extends l.t u) :
    optional.Plan :=
  ⟨l.p.src, ⟨l.p.q pos, l.p.s.log.live, phase⟩, l.p.ctx, u,
    l.p.mode.trans (congrArg specMode (l.ready.ext.trans ext).1.symm), rfl, ext.2.1,
    l.p.wide, l.p.children⟩

variable {l : Loop} {u : full.Parser} {a : Initial.Reply Full.Access}

def Propagates (l : Loop) (a : Initial.Reply Full.Access) : Prop :=
  ∀ why, why ≠ Initial.Failure.miss → a = .fail why → l.step = .fail why

theorem failure (l : Loop) {why : Initial.Failure} (ne : why ≠ .miss)
    (bad : l.step = .fail why) : l.answer = .fail why := by
  rw [answer, State.answer, Full.chainRest_fail bad, ite_eq_right ne]
  rfl

theorem rejected (l : Loop) (prop : l.Propagates a) {w : full.Parser}
    (ext : full.Extends l.t w) (more : full.Extends w u) {e : error.ParseError}
    (ne : e ≠ .Miss) (err : full.FailurePost w u e a) : l.post (.Err (.Parse e)) u := by
  refine ⟨(l.ready.ext.trans ext).trans more, ?_⟩
  cases e
  case Miss => contradiction
  case TooLarge => exact err
  all_goals exact l.failure (by intro bad; cases bad) (prop _ (by intro bad; cases bad) err)

theorem closed (l : Loop) (ext : full.Extends l.t u) (same : u.log.entries = l.t.log.entries)
    (miss : l.step = .fail .miss) : l.sends (.Done (.Ok (.Chain l.c))) u := by
  have ready := l.ready.move ext same
  apply Delivers.done
  refine ⟨ready.ext, l.v, l.c.stop.val, l.first.append {}, ?_, ⟨_, rfl, ready.rel⟩, ?_⟩
  · rw [answer, State.answer, Full.chainRest_fail miss, ite_eq_left rfl]
    rfl
  · simp [ready.tokens]

end Loop
end seedbed_typescript.parser.driver.chain
