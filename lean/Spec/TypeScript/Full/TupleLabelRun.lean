import Spec.TypeScript.Full.TupleOperandRun

namespace Spec.TypeScript.Full

open Initial

structure TupleLabel where
  dots : Option Token
  name : Token
  question : Option Token
  colon : Token

def tupleColon (src : Source) (ctx : Context) (dots : Option Token)
    (name question : Token) : Except Failure TupleLabel :=
  match scan src question.span.stop .normal ctx.mode with
  | .error e => .error (.lexical e)
  | .ok t => if t.kind = .colon then .ok ⟨dots, name, some question, t⟩ else .error .miss

def tupleQuestion (src : Source) (ctx : Context) (dots : Option Token)
    (name : Token) : Except Failure TupleLabel :=
  match scan src name.span.stop .normal ctx.mode with
  | .error e => .error (.lexical e)
  | .ok t =>
    if t.kind = .question then tupleColon src ctx dots name t
    else if t.kind = .colon then .ok ⟨dots, name, none, t⟩ else .error .miss

def tupleLabelAt (src : Source) (ctx : Context) (pos : Nat)
    (dots : Option Token) : Except Failure TupleLabel :=
  match scan src pos .normal ctx.mode with
  | .error e => .error (.lexical e)
  | .ok t =>
    if NameRole.property.accepts t.kind then tupleQuestion src ctx dots t else .error .miss

def readTupleLabel (src : Source) (ctx : Context) (pos : Nat)
    (active : Bool) : Except Failure TupleLabel :=
  match scan src pos .normal ctx.mode with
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

def namedTupleReply (src : Source) (ctx : Context) (pos : Nat) (active : Bool)
    (child : Nat → Reply Node) : Reply Node :=
  match readTupleLabel src ctx pos active with
  | .error e => .fail e
  | .ok l => (l.nodes ctx).apply ctx l.colon.span.stop (l.prefix pos)
      (tupleOperandReply src ctx l.colon.span.stop (child l.colon.span.stop))

def tupleElementReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match readTupleLabel src ctx pos true with
  | .error _ => markReply .tuple_element "unnamed" pos (call .tuple_element_type ctx pos)
  | .ok _ => markReply .tuple_element "named" pos (cutReply pos (call .named_tuple_member ctx pos))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem tupleLookRest (dots : Option Token) (pos : Nat) :
    eval (owner := .tuple_element) src call ctx pos (.look (.seq (.name .normal .property)
      (.seq (opt (tok .question)) (tok .colon)))) =
      match tupleLabelAt src ctx pos dots with
      | .error _ => .fail .miss
      | .ok _ => .hit () pos {} := by
  rw [eval, eval, eval, tupleLabelAt]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok word =>
    cases h : NameRole.property.accepts word.kind with
    | false => simp [h, Failure.speculate]
    | true =>
      have ne : word.kind ≠ .eof := by
        intro he
        rw [he] at h
        exact absurd h (by decide)
      simp only [ne_eq, ne, not_false_eq_true, and_true, ↓reduceIte,
        show jsxEscape .normal word.flags = false by rfl, Bool.false_eq_true, tupleQuestion]
      cases hq : scan src word.span.stop .normal ctx.mode with
      | error => simp [eval_opt, optReply, tok, eval, hq, Failure.speculate]
      | ok marker =>
        by_cases q : marker.kind = .question
        · cases hc : scan src marker.span.stop .normal ctx.mode with
          | error => simp [q, hq, hc, tupleColon, eval_opt, optReply, tok, eval, Failure.speculate]
          | ok colon =>
            by_cases c : colon.kind = .colon <;>
              simp [q, hq, hc, c, tupleColon, eval_opt, optReply, tok, eval, Failure.speculate]
        · by_cases c : marker.kind = .colon <;>
            simp [q, hq, c, eval_opt, optReply, tok, eval, Failure.speculate]

private theorem tupleLookPrefix {α β} {a : Body .tuple_element α} {b : Body .tuple_element β}
    {x : α} {q : Nat} {tr : Derivation}
    (hit : eval src call ctx pos a = .hit x q tr) :
    eval src call ctx pos (.look (.seq a b)) =
      match eval src call ctx q (.look b) with
      | .hit _ _ _ => .hit () pos {}
      | .fail why => .fail why := by
  rw [eval, eval, hit]
  cases hb : eval src call ctx q b <;> simp [eval, hb]

theorem eval_tupleNameAhead :
    eval src call ctx pos tupleNameAhead =
      match readTupleLabel src ctx pos true with
      | .error _ => .fail .miss
      | .ok _ => .hit () pos {} := by
  rw [tupleNameAhead, readTupleLabel]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, tok, hs, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .ellipsis
    · have h : eval (owner := .tuple_element) src call ctx pos (opt (tok .ellipsis)) =
          .hit (some t) t.span.stop {tokens := [t]} := by simp [eval_opt, optReply, eval, tok, hs, hk]
      rw [tupleLookPrefix h, tupleLookRest (some t)]
      simp only [ite_eq_left hk, ↓reduceIte]
      cases tupleLabelAt src ctx t.span.stop (some t) <;> rfl
    · have h : eval (owner := .tuple_element) src call ctx pos (opt (tok .ellipsis)) =
          .hit none pos {} := by simp [eval_opt, optReply, eval, tok, hs, hk]
      rw [tupleLookPrefix h, tupleLookRest none]
      simp only [ite_eq_right hk, ↓reduceIte]
      cases tupleLabelAt src ctx pos none <;> rfl

theorem run_incremental_tuple_element (d : Nat) (on : extra .tuple_element = true) :
    run (incremental extra) src (d + 1) .tuple_element ctx pos =
      tupleElementReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := tupleElement) on rfl]
  let read := run (incremental extra) src d
  change eval src read ctx pos tupleElement = tupleElementReply src ctx pos read
  have look := eval_tupleNameAhead (src := src) (call := read) (ctx := ctx) (pos := pos)
  rw [tupleElementReply]
  cases h : readTupleLabel src ctx pos true with
  | error => rw [h] at look; exact tupleElement_unnamed look
  | ok => rw [h] at look; exact tupleElement_named look

end Spec.TypeScript.Full
