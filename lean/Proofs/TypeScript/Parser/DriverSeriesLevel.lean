import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.DriverTypeOperatorOperand
import Spec.TypeScript.Full.TypeSeriesRun
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

abbrev NReply := Initial.Reply Full.Node
abbrev calls (src : reader.Input) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth

def Level.spec : Level → Full.TypeSeries
  | .Intersection => .intersection
  | .Union => .union

def Level.child : Level → rule.NodeRule
  | .Intersection => .TypeOperator
  | .Union => .IntersectionType

def Level.op : Level → token.TokenKind
  | .Intersection => .Ampersand
  | .Union => .Bar

theorem member_eq (l : Level) : member l = ok l.child := by cases l <;> rfl

theorem separator_eq (l : Level) : separator l = ok l.op := by cases l <;> rfl

theorem op_eq (l : Level) : specTokenKind l.op = l.spec.token := by cases l <;> rfl

theorem intersection_eq (l : Level) : intersection l = ok l.spec.isIntersection := by cases l <;> rfl

theorem Level.plain (l : Level) : nodeLike l.child = true := by cases l <;> rfl

theorem Level.strict (l : Level) : Full.ranks.strict (rule.decode (.Node l.child)) = true := by
  cases l <;> rfl

theorem read_eq (l : Level) (src : reader.Input) (depth : Nat) (ctx : Initial.Context) (pos : Nat) :
    l.spec.read (calls src depth) ctx pos = nodeRun src.spec depth l.child ctx pos := by
  cases l <;> rfl

def child (head : Head) (pos : Usize) : full.Request :=
  ⟨pos, head.list.depth, head.list.context⟩

def ask (head : Head) (pos : Usize) (k : rule.NodeRule) (phase : Phase) : Step :=
  .Call (.Node k) (child head pos) (.Types (.Series head phase))

theorem request_eq (head : Head) (pos : Usize) (k : rule.NodeRule) (phase : Phase) :
    request head pos k phase = ok (ask head pos k phase) := rfl

abbrev Goal (src : reader.Input) (s : full.Parser) (depth start : Nat) (answer : NReply) :=
  Delivers src (depth + 1) (cursorPost src start s answer)

structure Ready (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (depth start : Nat) (pos : Usize) (done : NReply → NReply) : Prop where
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src depth
  mode : ctx.mode = specMode t.mode
  context : head.list.context = full.project ctx
  level : head.list.depth.val = depth
  saved : head.list.saved = s.log.live
  ext : full.Extends s t
  bound : pos.val ≤ src.spec.bytes.length
  failure : ∀ why, done (.fail why) = .fail why
  next : ∀ (u : full.Parser) (item : cursor.Read) (v : Full.Node) (tr : Initial.Derivation),
    full.Extends t u → item.Valid src.spec pos.val u v item.stop.val →
    pos.val ≤ item.stop.val →
    trace.view u.log.entries = trace.view t.log.entries ++ tr.observed →
    advance src u head item ⦃ k out => Goal src s depth start (done (.hit v item.stop.val tr)) k out ⦄

theorem Ready.grow {src : reader.Input} [src.Fresh] {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
    {depth start : Nat} {pos : Usize} {done : NReply → NReply} (h : Ready src s t head ctx depth start pos done)
    (more : full.Extends t u) (same : u.log.entries = t.log.entries) :
    Ready src s u head ctx depth start pos done := by
  refine ⟨h.valid, h.wide, h.children, h.mode.trans (congrArg specMode more.1.symm),
    h.context, h.level, h.saved, h.ext.trans more, h.bound, h.failure, ?_⟩
  intro out item v tr ext rel lo tokens
  rw [same] at tokens
  exact h.next out item v tr (more.trans ext) rel lo tokens

end seedbed_typescript.parser.driver.type_series
