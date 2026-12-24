import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.TypeSeriesStep

namespace Spec.TypeScript.Full.TypeSeries

open Initial

def wrap (s : TypeSeries) (ctx : Context) (start : Nat) (span : Span) (items : List Node) : Node :=
  match s with
  | .union => Node.inContext ctx span .unionType (.many ⟨⟨start, span.stop⟩, items, false⟩ .nil)
  | .intersection => Node.inContext ctx span .intersectionType (.many ⟨⟨start, span.stop⟩, items, false⟩ .nil)

def complete (s : TypeSeries) (ctx : Context) (start : Nat) (anchor : Option Nat)
    (prior : List Node) (item : Node) (stop : Nat) : Node :=
  match anchor with
  | none => item
  | some left => s.wrap ctx start ⟨left, stop⟩ (prior ++ [item])

def rest (s : TypeSeries) (src : Read.Input) (ctx : Context) (call : Call Value)
    (start : Nat) (anchor : Option Nat) (prior : List Node) (item : Node) (pos fuel : Nat) :
    Reply Node :=
  match gather (s.step src ctx call) pos fuel with
  | .fail why => .fail why
  | .hit xs stop tr =>
    let value := if anchor.isNone && xs.isEmpty then item else
      s.wrap ctx start ⟨anchor.getD item.span.start, stop⟩ (prior ++ item :: xs)
    .hit value stop tr

def later (s : TypeSeries) (src : Read.Input) (ctx : Context) (call : Call Value)
    (start : Nat) (anchor : Option Nat) (prior : List Node) (item : Node)
    (pos fuel : Nat) (op : Token) (child : Reply Node) : Reply Node :=
  match child with
  | .fail why => .fail why
  | .hit next q first =>
    if q ≤ pos then .fail .noProgress
    else prependReply (s.marked "more" pos q (some op) first)
      (s.rest src ctx call start (some (anchor.getD item.span.start)) (prior ++ [item]) next q fuel)

def initial (s : TypeSeries) (src : Read.Input) (ctx : Context) (call : Call Value)
    (pos : Nat) (lead : Option Token) (child : Reply Node) : Reply Node :=
  match child with
  | .fail why => .fail why
  | .hit item q first =>
    prependReply (s.marked (if lead.isSome then "leading" else "first") pos q lead first)
      (s.rest src ctx call pos (lead.map (·.span.start)) [] item q (src.bytes.length - q + 1))

def reply (s : TypeSeries) (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = s.token then s.initial src ctx call pos (some t) (s.operand src ctx call t.span.stop)
    else s.initial src ctx call pos none (s.read call ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start fuel : Nat}
  {s : TypeSeries} {anchor : Option Nat} {prior : List Node} {item : Node}

theorem rest_succ {src : Read.Input} :
    s.rest src ctx call start anchor prior item pos (fuel + 1) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = s.token then
          s.later src ctx call start anchor prior item pos fuel t (s.operand src ctx call t.span.stop)
        else .hit (s.complete ctx start anchor prior item pos) pos {} := by
  rw [rest, gather, step]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = s.token
    case neg =>
      cases anchor <;> simp [hk, complete]
    simp only [ite_eq_left hk]
    cases hit : s.operand src ctx call t.span.stop with
    | fail why =>
      cases why <;> first | rfl | exact False.elim (operand_committed hit)
    | hit n q first =>
      by_cases le : q ≤ pos
      · simp only [later, ite_eq_left le]
      · simp only [later, ite_eq_right le, rest]
        cases gather (s.step src ctx call) q fuel <;> simp [prependReply]

theorem remaining {q : Nat} (bound : src.length - pos < fuel + 1)
    (advance : pos < q) (hi : q ≤ src.length) : src.length - q < fuel :=
  Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advance hi) advance)
    (Nat.le_of_lt_succ bound)

end Spec.TypeScript.Full.TypeSeries
