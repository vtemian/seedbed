import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AfterTypeRest

namespace Spec.TypeScript.Full

open Initial

def operatorAssertion (r : Rule) (t : Token) : Option Assertion :=
  if r = .relational then
    if t.precedingLineBreak then none
    else if t.kind = .kwAs then some .asType
    else if t.kind = .kwSatisfies then some .satisfies
    else none
  else none

def assertionTrace (a : Assertion) (pos : Nat) (t : Token) (stop : Nat)
    (tr : Derivation) : Derivation :=
  ⟨t :: tr.tokens, ⟨.relational, a.label.val, pos, stop⟩ :: tr.marks⟩

def assertionRight (ctx : Context) (call : Call Value) (pos : Nat) (t : Token)
    (a : Assertion) : Reply (Node → Node) :=
  if t.flags.fixed || t.flags.braced then .fail (.syntaxError t.span.start)
  else
    match cutReply t.span.stop (call .type ctx t.span.stop) with
    | .fail why => .fail why
    | .hit ty q tr => .hit (fun left => a.build ctx left ty) q (assertionTrace a pos t q tr)

def operatorFallbackStep (r : Rule) (src : Read.Input) (ctx : Context) (call : Call Value)
    (pos : Nat) (t : Token) : Reply (Node → Node) :=
  match operatorAssertion r t with
  | none => .fail .miss
  | some a =>
    bindReply (assertionRight ctx call pos t a) (fun mk q =>
      bindReply (gather (afterTypeStep src ctx call) q (src.bytes.length - q + 1)) (fun xs stop =>
        .hit (fun left => xs.foldl (fun x f => f x) (mk left)) stop {}))

def operatorFallback (r : Rule) (src : Read.Input) (ctx : Context) (call : Call Value)
    (left : Node) (pos : Nat) (t : Token) (more : Node → Nat → Reply Node) : Reply Node :=
  match operatorAssertion r t with
  | none => .hit left pos {}
  | some a =>
    if t.flags.fixed || t.flags.braced then .fail (.syntaxError t.span.start)
    else
      match cutReply t.span.stop (call .type ctx t.span.stop) with
      | .fail why => .fail why
      | .hit ty q tr =>
        prependReply (assertionTrace a pos t q tr)
          (afterTypeRest src ctx call (a.build ctx left ty) q (src.bytes.length - q + 1) more)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private theorem eval_assertionTail (a : Assertion) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos a.tail =
      if t.kind = a.token then
        if t.precedingLineBreak then .fail .miss else assertionRight ctx call pos t a
      else .fail .miss := by
  have active : enabled .relational a.label ctx = true := by cases a <;> rfl
  rw [Assertion.tail, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, Doc.eval,
    postfixToken, Doc.eval, tok, Doc.eval, hs]
  by_cases keyword : t.kind = a.token
  case neg => simp [keyword, markReply]
  have ne : t.kind ≠ .eof := by rw [keyword]; cases a <;> decide
  simp only [ite_eq_left (And.intro keyword ne), ite_eq_left keyword]
  cases t.precedingLineBreak with
  | true => rfl
  | false =>
    simp only [Bool.not_false, ↓reduceIte, assertionRight]
    cases (t.flags.fixed || t.flags.braced) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Doc.eval_cut, Doc.eval_ref]
      cases cutReply t.span.stop (call .type ctx t.span.stop) <;> rfl

private theorem choice_end (a : Reply (Node → Node)) :
    choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem eval_assertionHead (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (.choice Assertion.asType.tail Assertion.satisfies.tail) =
      match operatorAssertion .relational t with
      | none => .fail .miss
      | some a => assertionRight ctx call pos t a := by
  rw [Doc.eval_choice, eval_assertionTail (src := src) .asType hs, eval_assertionTail (src := src) .satisfies hs]
  simp only [operatorAssertion, Assertion.token, ↓reduceIte]
  cases t.precedingLineBreak with
  | true => simp [choiceReply]
  | false =>
    by_cases first : t.kind = .kwAs
    · have other : t.kind ≠ .kwSatisfies := by rw [first]; decide
      simp only [Bool.false_eq_true, ite_eq_left first, ite_eq_right other, ↓reduceIte, choice_end]
    by_cases second : t.kind = .kwSatisfies <;>
      simp [first, second, choiceReply]

theorem eval_relationalAssertion (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos assertionSuffix =
      operatorFallbackStep .relational src ctx call pos t := by
  rw [assertionSuffix, Doc.eval_map, Doc.eval_seq, eval_assertionHead (src := src) hs]
  simp only [Doc.eval_many, eval_afterType (src := src), bindReply_assoc, bindReply_pure, operatorFallbackStep]
  cases operatorAssertion .relational t <;> rfl

end Spec.TypeScript.Full
