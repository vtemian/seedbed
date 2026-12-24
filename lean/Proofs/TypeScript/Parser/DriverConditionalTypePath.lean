import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverAnnotation
import Spec.TypeScript.Full.ConditionalTypeRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

def wrap (head : Head) (first tail : Initial.Derivation) (a : Initial.Reply Full.Node) :=
  Initial.prependReply first (Initial.markReply .conditional_type "extends"
    head.check.stop.val (Initial.prependReply tail (Initial.cutReply head.q.pos.val a)))

abbrev calls (src : reader.Input) (head : Head) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val

abbrev goal (src : reader.Input) (s : full.Parser) (head : Head) (first tail : Initial.Derivation)
    (a : Initial.Reply Full.Node) :=
  Delivers src (head.q.depth.val + 1) (cursorPost src head.q.pos.val s (wrap head first tail a))

theorem wrap_hit {α : Type} (head : Head) (first tail : Initial.Derivation) (x : α)
    (p : Nat) (tr : Initial.Derivation) (k : α → Nat → Initial.Reply Full.Node) :
    wrap head first tail (Initial.bindReply (.hit x p tr) k) =
      wrap head first (tail.append tr) (k x p) := by
  simp only [Initial.bindReply, wrap]
  cases k x p with
  | fail why => cases why <;> rfl
  | hit => simp [Initial.cutReply, Initial.prependReply, Initial.markReply, Initial.Derivation.append]

structure Ready (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (check : Full.Node) (first tail : Initial.Derivation) (pos : Usize) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.q.context = full.project ctx
  valid : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.q.depth.val
  saved : head.saved = s.log.live
  ext : full.Extends s t
  rel : full.NodeRel src.spec t head.check.node check head.check.node.span.stop.val
  lo : head.check.node.span.start.val ≤ head.q.pos.val
  base : head.q.pos.val ≤ pos.val
  hi : pos.val ≤ src.spec.bytes.length
  tokens : t.log.tokens.map specToken =
    s.log.tokens.map specToken ++ first.tokens ++ tail.tokens

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {check : Full.Node} {first tail : Initial.Derivation} {pos : Usize}

theorem Ready.move (h : Ready src s t head ctx check first tail pos)
    (p : Usize) (tr : Initial.Derivation) (more : full.Extends t u)
    (lo : pos.val ≤ p.val) (hi : p.val ≤ src.spec.bytes.length)
    (ht : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u head ctx check first (tail.append tr) p :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.width,
    h.children, h.saved, h.ext.trans more, h.rel.grow more, h.lo, h.base.trans lo, hi,
    by simp [ht, h.tokens, Initial.Derivation.append]⟩

def scope : Phase → Initial.Scope
  | .Bound => .conditionalBound
  | .Yes _ | .No _ _ => .conditionalArm

theorem child_eq (head : Head) (phase : Phase) (pos : Usize) (ctx : Initial.Context)
    (hc : head.q.context = full.project ctx) :
    child head phase pos = ok ⟨pos, head.q.depth, full.project (ctx.enter (scope phase))⟩ := by
  cases phase <;> simp only [child, hc, Std.bind_ok] <;> rfl

def accept (src : reader.Input) (head : Head) (phase : Phase)
    (read : Result (Step × full.Parser)) : Result (Step × full.Parser) := do
  let (k, u) ← read
  match k with
  | .Call _ _ _ => ok (k, u)
  | .Doc _ _ _ _ => ok (k, u)
  | .Done r =>
    match r with
    | .Ok v =>
      match v with
      | .Node p => advance src u head phase ⟨p, p.span.stop⟩
      | .Items _ => ok (k, u)
      | .Delimited _ _ => ok (k, u)
      | .At _ _ => ok (k, u)
      | .Access _ => ok (k, u)
      | .Chain _ => ok (k, u)
      | .Terminator _ => ok (k, u)
    | .Err _ => ok (k, u)

def NextProof (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (check : Full.Node) (first : Initial.Derivation) (phase : Phase)
    (k : Full.Node → Nat → Initial.Reply Full.Node) : Prop :=
  ∀ (u : full.Parser) (p : cursor.Read) (v : Full.Node) (last : Initial.Derivation),
    full.Extends t u → Ready src s u head ctx check first last p.stop →
    p.Valid src.spec head.q.pos.val u v p.stop.val →
    advance src u head phase p ⦃ next out =>
      goal src s head first last (k v p.stop.val) next out ⦄

theorem NextProof.grow {phase : Phase} {k : Full.Node → Nat → Initial.Reply Full.Node}
    (h : NextProof src s t head ctx check first phase k) (more : full.Extends t u) :
    NextProof src s u head ctx check first phase k :=
  fun v p node last ext => h v p node last (more.trans ext)

end seedbed_typescript.parser.driver.conditional_type
