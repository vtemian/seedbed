import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TupleOperandRun

namespace Spec.TypeScript.Full

open Initial

structure TupleLabel where
  dots : Option Token
  name : Token
  question : Option Token
  colon : Token

def tupleColon (src : Read.Input) (ctx : Context) (dots : Option Token)
    (name question : Token) : Except Failure TupleLabel :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes question.span.stop .normal with
  | .error e => .error (.lexical e)
  | .ok t => if t.kind = .colon then .ok ⟨dots, name, some question, t⟩ else .error .miss

def tupleQuestion (src : Read.Input) (ctx : Context) (dots : Option Token)
    (name : Token) : Except Failure TupleLabel :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes name.span.stop .normal with
  | .error e => .error (.lexical e)
  | .ok t =>
    if t.kind = .question then tupleColon src ctx dots name t
    else if t.kind = .colon then .ok ⟨dots, name, none, t⟩ else .error .miss

def tupleLabelAt (src : Read.Input) (ctx : Context) (pos : Nat)
    (dots : Option Token) : Except Failure TupleLabel :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .error (.lexical e)
  | .ok t =>
    if NameRole.property.accepts t.kind then tupleQuestion src ctx dots t else .error .miss

def readTupleLabel (src : Read.Input) (ctx : Context) (pos : Nat)
    (active : Bool) : Except Failure TupleLabel :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .error (.lexical e)
  | .ok t =>
    if active then
      if t.kind = .ellipsis then tupleLabelAt src ctx t.span.stop (some t)
      else tupleLabelAt src ctx pos none
    else .error .exhausted

def TupleLabel.nodes (l : TupleLabel) (ctx : Context) : TuplePrefix :=
  .named (l.dots.map fun t => Node.inContext ctx t.span .dotDotDotToken .nil)
    (Node.inContext ctx l.name.span .identifier (.derived .nil))
    (l.question.map fun t => Node.inContext ctx t.span .questionToken .nil)

def TupleLabel.prefix (l : TupleLabel) (pos stop : Nat) : Derivation :=
  let p := (l.dots.map (·.span.stop)).getD pos
  let label := if l.question.isSome then "optional" else "name"
  let dots := if l.dots.isSome then [Mark.mk .named_tuple_member "rest" pos p] else []
  ⟨l.dots.toList ++ [l.name] ++ l.question.toList ++ [l.colon],
    dots ++ [⟨.named_tuple_member, label, p, stop⟩, ⟨.property_identifier, "name", p, l.name.span.stop⟩]⟩

def namedTupleReply (src : Read.Input) (ctx : Context) (pos : Nat) (active : Bool)
    (child : Nat → Reply Node) : Reply Node :=
  match readTupleLabel src ctx pos active with
  | .error e => .fail e
  | .ok l => (l.nodes ctx).apply ctx l.colon.span.stop (l.prefix pos)
      (tupleOperandReply src ctx l.colon.span.stop (child l.colon.span.stop))

def tupleElementReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match readTupleLabel src ctx pos true with
  | .error _ => markReply .tuple_element "unnamed" pos (call .tuple_element_type ctx pos)
  | .ok _ => markReply .tuple_element "named" pos (cutReply pos (call .named_tuple_member ctx pos))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem tupleLookRest (dots : Option Token) (pos : Nat) :
    Doc.eval (owner := .tuple_element) src.entry src.bytes call ctx pos (.look (.seq (.name .normal .property)
      (.seq (opt (tok .question)) (tok .colon)))) =
      match tupleLabelAt src ctx pos dots with
      | .error _ => .fail .miss
      | .ok _ => .hit () pos {} := by
  rw [Doc.eval, Doc.eval, Doc.eval, tupleLabelAt]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok word =>
    cases h : NameRole.property.accepts word.kind with
    | false => simp [h, Failure.speculate]
    | true =>
      have ne : word.kind ≠ .eof := NameRole.accepts_ne_eof h
      simp only [h, ne_eq, ne, not_false_eq_true, and_true, ↓reduceIte,
        show jsxEscape .normal word.flags = false by rfl, Bool.false_eq_true, tupleQuestion]
      cases hq : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
      | error => simp [Doc.eval_opt, optReply, tok, Doc.eval, hq, Failure.speculate]
      | ok marker =>
        by_cases q : marker.kind = .question
        · cases hc : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes marker.span.stop .normal with
          | error => simp [q, hq, hc, tupleColon, Doc.eval_opt, optReply, tok, Doc.eval, Failure.speculate]
          | ok colon =>
            by_cases c : colon.kind = .colon <;>
              simp [q, hq, hc, c, tupleColon, Doc.eval_opt, optReply, tok, Doc.eval, Failure.speculate]
        · by_cases c : marker.kind = .colon <;>
            simp [q, hq, c, Doc.eval_opt, optReply, tok, Doc.eval, Failure.speculate]

private theorem tupleLookPrefix {α β} {a : Body .tuple_element α} {b : Body .tuple_element β}
    {x : α} {q : Nat} {tr : Derivation}
    (hit : Doc.eval src.entry src.bytes call ctx pos a = .hit x q tr) :
    Doc.eval src.entry src.bytes call ctx pos (.look (.seq a b)) =
      match Doc.eval src.entry src.bytes call ctx q (.look b) with
      | .hit _ _ _ => .hit () pos {}
      | .fail why => .fail why := by
  rw [Doc.eval, Doc.eval, hit]
  cases hb : Doc.eval src.entry src.bytes call ctx q b <;> simp [Doc.eval, hb]

theorem eval_tupleNameAhead :
    Doc.eval src.entry src.bytes call ctx pos tupleNameAhead =
      match readTupleLabel src ctx pos true with
      | .error _ => .fail .miss
      | .ok _ => .hit () pos {} := by
  rw [tupleNameAhead, readTupleLabel]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval_opt, optReply, Doc.eval, tok, hs, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .ellipsis
    · have h : Doc.eval (owner := .tuple_element) src.entry src.bytes call ctx pos (opt (tok .ellipsis)) =
          .hit (some t) t.span.stop {tokens := [t]} := by simp [Doc.eval_opt, optReply, Doc.eval, tok, hs, hk]
      rw [tupleLookPrefix h, tupleLookRest (some t)]
      simp only [ite_eq_left hk, ↓reduceIte]
      cases tupleLabelAt src ctx t.span.stop (some t) <;> rfl
    · have h : Doc.eval (owner := .tuple_element) src.entry src.bytes call ctx pos (opt (tok .ellipsis)) =
          .hit none pos {} := by simp [Doc.eval_opt, optReply, Doc.eval, tok, hs, hk]
      rw [tupleLookPrefix h, tupleLookRest none]
      simp only [ite_eq_right hk, ↓reduceIte]
      cases tupleLabelAt src ctx pos none <;> rfl

theorem run_incremental_tuple_element (d : Nat) (on : extra .tuple_element = true) :
    Read.run (incremental extra) src (d + 1) .tuple_element ctx pos =
      tupleElementReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := tupleElement) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos tupleElement = tupleElementReply src ctx pos read
  have look := eval_tupleNameAhead (src := src) (call := read) (ctx := ctx) (pos := pos)
  rw [tupleElementReply]
  cases h : readTupleLabel src ctx pos true with
  | error => rw [h] at look; exact tupleElement_unnamed look
  | ok => rw [h] at look; exact tupleElement_named look

end Spec.TypeScript.Full
