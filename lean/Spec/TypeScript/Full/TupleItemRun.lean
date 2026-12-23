import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

def tuplePending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .tuple_element

inductive TupleSlot where
  | lexical (e : Diagnostic)
  | strict (offset : Nat)
  | hole (comma : Token)
  | element
  | done

def tupleSlot (src : Source) (ctx : Context) (pos : Nat) : TupleSlot :=
  match scan src pos .normal ctx.mode with
  | .error e => .lexical e
  | .ok t =>
    if t.kind = .comma then
      if ctx.flags.typeProbe then .hole t else .strict t.span.start
    else if typeAheadAt src ctx t then .element else .done

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {t : Token}
  {extra : Rule → Bool}

theorem tuplePending_run (off : extra .tuple_element = false) :
    run (incremental extra) src d .tuple_element ctx pos = .fail (tuplePending d) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem tupleSlot_hole (hit : tupleSlot src ctx pos = .hole t) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = .comma := by
  unfold tupleSlot at hit
  split at hit
  · contradiction
  next first hs =>
    split at hit
    next hk =>
      split at hit
      · cases hit; exact ⟨hs, hk⟩
      · contradiction
    · split at hit <;> contradiction

private def tupleStart : Body .tuple_type Unit :=
  typeStart (.validate (fun c x =>
    if !c.flags.typeProbe && x.kind == .comma then some x.span.start else none) (.peek .normal))

private def tupleActual : Body .tuple_type Node :=
  .map Prod.snd (.seq tupleStart (.ref .tuple_element))

private def tupleAdjacent : Body .tuple_type Node :=
  .map Prod.snd (.seq (.guard (fun c _ => c.flags.typeProbe) .context) tupleActual)

private theorem tupleStart_other (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind ≠ .comma) :
    eval src call ctx pos tupleStart =
      if typeAheadAt src ctx t then .hit () pos {} else .fail .miss := by
  rw [← typeStart_result (r := .tuple_type) (call := call) hs]
  have same : eval (owner := .tuple_type) src call ctx pos
      (.guard (fun c (x : Token) => typeArgumentLead c x.kind) (.validate (fun c (x : Token) =>
        if !c.flags.typeProbe && x.kind == .comma then some x.span.start else none) (.peek .normal))) =
      eval (owner := .tuple_type) src call ctx pos
        (.guard (fun c (x : Token) => typeArgumentLead c x.kind) (.peek .normal)) := by
    simp [eval, hs, hk]
  simp only [tupleStart, typeStart, eval_choice, eval_map, same]

private theorem tupleAdjacent_miss (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .comma) (probe : ctx.flags.typeProbe = true) :
    eval src call ctx pos tupleAdjacent = .fail .miss := by
  have lead : typeArgumentLead ctx .comma = false := by
    simp [typeArgumentLead, show NameRole.ordinary.accepts .comma = false by decide +kernel]
  simp [tupleAdjacent, tupleActual, tupleStart, typeStart, groupedTypeStart, signedTypeStart,
    eval, tok, hs, hk, probe, lead, Failure.speculate]

theorem eval_tupleItem (blocked : ∀ q, call .tuple_element ctx q = .fail (tuplePending d)) :
    eval src call ctx pos tupleItem =
      match tupleSlot src ctx pos with
      | .lexical e => .fail (.lexical e)
      | .strict offset => .fail (.syntaxError offset)
      | .element => .fail (tuplePending d)
      | .done => .fail .miss
      | .hole _ => .hit [Node.missingType ctx pos] pos {} := by
  change eval src call ctx pos (.map (fun (n, ns) => n :: ns)
    (.seq (.choice missingTypeArgument tupleActual) (.many tupleAdjacent))) = _
  rw [eval, eval, eval_choice, missingTypeArgument_result, tupleSlot]
  cases hs : scan src pos .normal ctx.mode with
  | error e =>
    cases ctx.flags.typeProbe <;>
      simp [choiceReply, tupleActual, tupleStart, typeStart, groupedTypeStart, tok, eval,
        hs, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .comma
    · cases hp : ctx.flags.typeProbe with
      | false =>
        simp [hk, choiceReply, tupleActual, tupleStart, typeStart, groupedTypeStart, tok, eval,
          hs, hp, Failure.speculate]
      | true =>
        simp only [ite_eq_left hk, ↓reduceIte, choiceReply]
        rw [eval_many, gather]
        simp only [tupleAdjacent_miss hs hk hp] <;> rfl
    · have act : eval src call ctx pos tupleActual =
          if typeAheadAt src ctx t then .fail (tuplePending d) else .fail .miss := by
        rw [tupleActual, eval, eval, tupleStart_other hs hk]
        cases typeAheadAt src ctx t with
        | false => rfl
        | true =>
          dsimp only
          rw [eval_ref, blocked]
      rw [act]
      cases ctx.flags.typeProbe <;> cases typeAheadAt src ctx t <;>
        simp only [ite_eq_right hk, ↓reduceIte, choiceReply] <;> rfl

end Spec.TypeScript.Full
