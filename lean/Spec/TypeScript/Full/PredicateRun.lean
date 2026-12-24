import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.TypePredicateEval

namespace Spec.TypeScript.Full

open Initial

def predicateLabel (label : String) : Reply Node → Reply (String × Node)
  | .fail why => .fail why
  | .hit value stop tr => .hit (label, value) stop tr

def predicateSubject (a b : Reply Node) : Reply (String × Node) :=
  choiceReply (predicateLabel "this" a) (predicateLabel "name" b)

structure PredicateHead where
  modifier : Option Token
  label : String
  subject : Node
  first : Derivation

def PredicateHead.mod (h : PredicateHead) (ctx : Context) : Option Node :=
  h.modifier.map fun t => Node.inContext ctx t.span .assertsKeyword .nil

def PredicateHead.prefix (h : PredicateHead) (pos q : Nat) : Derivation :=
  match h.modifier with
  | none => h.first
  | some t => ⟨t :: h.first.tokens, ⟨.asserts_predicate, h.label, pos, q⟩ :: h.first.marks⟩

theorem PredicateHead.prefix_tokens (h : PredicateHead) (pos q : Nat) :
    (h.prefix pos q).tokens = h.modifier.toList ++ h.first.tokens := by
  cases hm : h.modifier <;> simp [PredicateHead.prefix, hm]

def predicateFinish (ctx : Context) (pos q : Nat) (h : PredicateHead) (kw : Token)
    (target : Reply Node) : Reply Node :=
  match cutReply kw.span.stop target with
  | .fail why => .fail why
  | .hit ty stop tr =>
    let value := Node.predicate ctx (h.mod ctx) h.subject (some ty)
    let rest : Derivation := ⟨kw :: tr.tokens, tr.marks⟩
    match h.modifier with
    | none => markReply .type_predicate h.label pos (.hit value stop (h.first.append rest))
    | some _ => prependReply (h.prefix pos q)
        (markReply .asserts_predicate "is" q (.hit value stop rest))

def predicateBare (ctx : Context) (pos q : Nat) (h : PredicateHead) : Reply Node :=
  match h.modifier with
  | none => .fail .miss
  | some _ => .hit (Node.predicate ctx (h.mod ctx) h.subject none) q (h.prefix pos q)

def predicateTail (src : Read.Input) (ctx : Context) (pos q : Nat)
    (h : PredicateHead) (ty : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwIs ∧ (h.modifier.isSome || !kw.precedingLineBreak) then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else predicateFinish ctx pos q h kw (typeOperandReply src ctx kw.span.stop (ty kw.span.stop))
    else predicateBare ctx pos q h

def predicateAfterSubject (src : Read.Input) (ctx : Context) (pos : Nat)
    (ty : Nat → Reply Node) (modifier : Option Token) : Reply (String × Node) → Reply Node
  | .fail why => .fail why
  | .hit (label, value) stop tr =>
    predicateTail src ctx pos stop ⟨modifier, label, value, tr⟩ ty

def predicateSimple (src : Read.Input) (ctx : Context) (pos d : Nat) (ty : Nat → Reply Node) :=
  predicateAfterSubject src ctx pos ty none
    (predicateSubject (Read.run grammar src d .this_type ctx pos)
      (Read.run grammar src d .identifier_reference ctx pos))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem eval_predicateTarget {r : Rule} :
    Doc.eval src.entry src.bytes call ctx pos (predicateTarget (r := r)) =
      typeOperandReply src ctx pos (call .type ctx pos) := by
  unfold typeOperandReply
  cases probe : ctx.flags.typeProbe with
  | false => exact predicateTarget_strict probe
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | error => simp [predicateTarget, missingTypeAt, typeOperandEnd, Doc.eval, probe, hs]
    | ok t =>
      cases hb : typeOperandBoundary t.kind <;>
        simp [predicateTarget, missingTypeAt, typeOperandEnd, Doc.eval, probe, hs, hb,
          Node.missingType, Derivation.append]

private theorem eval_predicatePart (label : Alternative .type_predicate)
    (enabled : Initial.enabled .type_predicate label ctx = true)
    (parser : Body .type_predicate Node) :
    Doc.eval src.entry src.bytes call ctx pos (predicatePart label parser) =
      predicateAfterSubject src ctx pos (call .type ctx) none
        (predicateLabel label.val (Doc.eval src.entry src.bytes call ctx pos parser)) := by
  rw [predicatePart, Doc.eval_tag, ite_eq_left enabled, Doc.eval_mapWithContext, Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos parser with
  | fail => rfl
  | hit v q first =>
    simp only [predicateLabel, predicateAfterSubject, predicateTail]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => simp [predicateIs, Doc.eval, hs, markReply]
    | ok t =>
      by_cases hk : t.kind = .kwIs
      case neg =>
        cases hb : t.precedingLineBreak <;>
          simp [predicateIs, Doc.eval, typeKeyword, tok, hs, hb, hk, predicateBare, markReply]
      cases hb : t.precedingLineBreak with
      | true => simp [predicateIs, Doc.eval, hs, hb, predicateBare, markReply]
      | false =>
        rw [Doc.eval, predicateIs, Doc.eval, Doc.eval, Doc.peek_guard _ hs]
        simp only [hb, Bool.not_false, ↓reduceIte, Read.eval_typeKeyword (src := src) .kwIs (by decide), hs, hk,
          Option.isSome_none, Bool.or_true, and_true]
        by_cases escaped : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) = true
        · simp [escaped, markReply]
        simp only [ite_eq_right escaped, Doc.eval_cut, eval_predicateTarget (src := src), predicateFinish]
        cases cutReply t.span.stop (typeOperandReply src ctx t.span.stop (call .type ctx t.span.stop))
          <;> simp [markReply, Derivation.append, PredicateHead.mod]

private theorem this_excludes_reference {v : Node} {stop : Nat} {tr : Derivation}
    (hit : Read.run grammar src d .this_type ctx pos = .hit v stop tr) :
    Read.run grammar src d .identifier_reference ctx pos = .fail .miss := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Read.run_this_type, Read.thisTypeReply] at hit
    rw [Read.run_identifier_reference]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rw [hs] at hit; cases hit
    | ok t =>
      rw [hs] at hit
      by_cases hk : t.kind = .kwThis
      · simp [nameReply, hk, show NameRole.ordinary.accepts .kwThis = false by decide +kernel]
      · simp [hk] at hit

theorem predicate_leaf {r : Rule} (ok : available r = true) :
    Read.run (incremental extra) src d r = Read.run grammar src d r := by
  simp only [Read.incremental_available ok]

theorem run_incremental_type_predicate (d : Nat) (on : extra .type_predicate = true) :
    Read.run (incremental extra) src (d + 1) .type_predicate ctx pos =
      predicateSimple src ctx pos d (Read.run (incremental extra) src d .type ctx) := by
  rw [Read.incremental_step (body := typePredicate) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typePredicate = _
  rw [typePredicate, Doc.eval_choice, thisPredicate, namedPredicate,
    eval_predicatePart (src := src) ⟨"this", by decide⟩ (by rfl),
    eval_predicatePart (src := src) ⟨"name", by decide⟩ (by rfl), Doc.eval_ref, Doc.eval_ref,
    predicateSimple, predicateSubject,
    predicate_leaf (r := .this_type) rfl, predicate_leaf (r := .identifier_reference) rfl]
  cases ht : Read.run grammar src d .this_type ctx pos with
  | fail why => cases why <;> rfl
  | hit v stop tr =>
    rw [this_excludes_reference ht]
    simp only [predicateLabel, predicateAfterSubject, choiceReply]
    cases predicateTail src ctx pos stop ⟨none, "this", v, tr⟩ (Read.run (incremental extra) src d .type ctx) with
    | fail why => cases why <;> rfl
    | hit => rfl

end Spec.TypeScript.Full
