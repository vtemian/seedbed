import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

inductive TupleSlot where
  | lexical (e : Diagnostic)
  | strict (offset : Nat)
  | hole (comma : Token)
  | element
  | done

def tupleSlot (src : Read.Input) (ctx : Context) (pos : Nat) : TupleSlot :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .lexical e
  | .ok t =>
    if t.kind = .comma then
      if ctx.flags.typeProbe then .hole t else .strict t.span.start
    else if typeAheadAt src ctx t then .element else .done

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {t : Token}
  {extra : Rule → Bool}

theorem tupleSlot_hole (hit : tupleSlot src ctx pos = .hole t) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .comma := by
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

private theorem tupleStart_other (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind ≠ .comma) :
    Doc.eval src.entry src.bytes call ctx pos tupleStart =
      if typeAheadAt src ctx t then .hit () pos {} else .fail .miss := by
  rw [← typeStart_result (r := .tuple_type) (call := call) hs]
  have same : Doc.eval (owner := .tuple_type) src.entry src.bytes call ctx pos
      (.guard (fun c (x : Token) => typeArgumentLead c x.kind) (.validate (fun c (x : Token) =>
        if !c.flags.typeProbe && x.kind == .comma then some x.span.start else none) (.peek .normal))) =
      Doc.eval (owner := .tuple_type) src.entry src.bytes call ctx pos
        (.guard (fun c (x : Token) => typeArgumentLead c x.kind) (.peek .normal)) := by
    simp [Doc.eval, hs, hk]
  simp only [tupleStart, typeStart, Doc.eval_choice, Doc.eval_map, same]

def tupleOne (src : Read.Input) (ctx : Context) (child : Nat → Reply Node) (pos : Nat) : Reply Node :=
  match tupleSlot src ctx pos with
  | .lexical e => .fail (.lexical e)
  | .strict offset => .fail (.syntaxError offset)
  | .element => child pos
  | .hole _ | .done => .fail .miss

def tupleNext (src : Read.Input) (ctx : Context) (child : Nat → Reply Node) (pos : Nat) : Reply Node :=
  if ctx.flags.typeProbe then tupleOne src ctx child pos else .fail .miss

def tupleChunk (src : Read.Input) (ctx : Context) (child : Nat → Reply Node) (pos : Nat) :
    Reply (List Node) :=
  match tupleSlot src ctx pos with
  | .hole _ => .hit [Node.missingType ctx pos] pos {}
  | _ =>
    match tupleOne src ctx child pos with
    | .fail why => .fail why
    | .hit value q first =>
      match gather (tupleNext src ctx child) q (src.bytes.length - q + 1) with
      | .fail why => .fail why
      | .hit vs stop rest => .hit (value :: vs) stop (first.append rest)

private theorem eval_tupleActual :
    Doc.eval src.entry src.bytes call ctx pos tupleActual = tupleOne src ctx (call .tuple_element ctx) pos := by
  rw [tupleActual, Doc.eval, Doc.eval, tupleOne, tupleSlot]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp [tupleStart, typeStart, groupedTypeStart, tok, Doc.eval, hs, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .comma
    · have lead : typeArgumentLead ctx .comma = false := by
        simp [typeArgumentLead, show NameRole.ordinary.accepts .comma = false by decide +kernel]
      cases hp : ctx.flags.typeProbe <;>
        simp [tupleStart, typeStart, groupedTypeStart, signedTypeStart, Doc.eval, tok, hs,
          hk, hp, lead, Failure.speculate]
    · rw [tupleStart_other hs hk]
      cases h : typeAheadAt src ctx t <;> cases hc : call .tuple_element ctx pos <;>
        simp [Doc.eval_ref, hk, h, hc, Derivation.append]

private theorem eval_tupleAdjacent :
    Doc.eval src.entry src.bytes call ctx pos tupleAdjacent = tupleNext src ctx (call .tuple_element ctx) pos := by
  rw [tupleAdjacent, Doc.eval, Doc.eval, Doc.eval, Doc.eval, tupleNext]
  cases ctx.flags.typeProbe with
  | false => rfl
  | true =>
    simp only [↓reduceIte, eval_tupleActual (src := src)]
    cases tupleOne src ctx (call .tuple_element ctx) pos <;> rfl

theorem eval_tupleItem :
    Doc.eval src.entry src.bytes call ctx pos tupleItem = tupleChunk src ctx (call .tuple_element ctx) pos := by
  change Doc.eval src.entry src.bytes call ctx pos (.map (fun (n, ns) => n :: ns)
    (.seq (.choice missingTypeArgument tupleActual) (.many tupleAdjacent))) = _
  rw [Doc.eval, Doc.eval, Doc.eval_choice, missingTypeArgument_result, eval_tupleActual (src := src)]
  have next : (fun p => Doc.eval src.entry src.bytes call ctx p tupleAdjacent) =
      tupleNext src ctx (call .tuple_element ctx) := by
    funext p
    exact eval_tupleAdjacent (src := src)
  simp only [Doc.eval_many, next, tupleChunk]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    cases hp : ctx.flags.typeProbe <;> simp [tupleSlot, tupleOne, hs, choiceReply]
  | ok t =>
    by_cases hk : t.kind = .comma
    · cases hp : ctx.flags.typeProbe with
      | false => simp [hp, hs, hk, tupleSlot, tupleOne, choiceReply]
      | true =>
        have miss : tupleNext src ctx (call .tuple_element ctx) pos = .fail .miss := by
          simp [tupleNext, tupleOne, hp, tupleSlot, hs, hk]
        simp only [hp, hk, ↓reduceIte, choiceReply, tupleSlot, hs, gather, miss]
        rfl
    · cases ha : typeAheadAt src ctx t with
      | false =>
        cases hp : ctx.flags.typeProbe <;> simp [hs, hk, ha, tupleSlot, tupleOne, choiceReply]
      | true =>
        simp only [tupleSlot, tupleOne, hs, ha, ite_eq_right hk, ↓reduceIte, ite_self, choiceReply]
        cases call .tuple_element ctx pos with
        | fail => rfl
        | hit n q tr =>
          dsimp only
          cases gather (tupleNext src ctx (call .tuple_element ctx)) q (src.bytes.length - q + 1) <;> rfl

end Spec.TypeScript.Full
