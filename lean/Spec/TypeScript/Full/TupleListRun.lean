import Spec.TypeScript.Full.CommaAfterRun
import Spec.TypeScript.Full.TupleItemRun
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def tupleList (src : Source) (ctx : Context) (d : Nat) (items : Items Node) :
    Nat → Reply (Items Node)
  | 0 => .fail .noProgress
  | fuel + 1 =>
    match tupleSlot src ctx items.span.stop with
    | .lexical e => .fail (.lexical e)
    | .strict offset => .fail (.syntaxError offset)
    | .element => .fail (tuplePending d)
    | .done => .hit items items.span.stop {}
    | .hole c => prependReply {tokens := [c]} (tupleList src ctx d
        (pushArray items (Node.missingType ctx items.span.stop) c.span.stop true) fuel)

def flattenTuple (items : Items (List Node)) : Items Node :=
  ⟨items.span, items.values.flatten, items.trailingComma⟩

def compoundItems {α : Type} (f : Items α → Items Node) : Reply (Items α) → Reply (Items Node)
  | .fail why => .fail why
  | .hit items stop tr => .hit (f items) stop tr

variable {src : Source} {call : Call Value} {ctx : Context} {pos d fuel : Nat} {t : Token}
  {items : Items Node}

theorem tupleList_committed : tupleList src ctx d items fuel ≠ .fail .miss := by
  induction fuel generalizing items with
  | zero => simp [tupleList]
  | succ fuel ih =>
    rw [tupleList]
    cases tupleSlot src ctx items.span.stop with
    | lexical | strict | done => simp
    | element => cases d <;> simp [tuplePending]
    | hole c =>
      dsimp only
      specialize ih (items := pushArray items (Node.missingType ctx items.span.stop) c.span.stop true)
      cases h : tupleList src ctx d
          (pushArray items (Node.missingType ctx items.span.stop) c.span.stop true) fuel with
      | hit => simp [prependReply]
      | fail => rw [h] at ih; exact ih

private def collectTuple (src : Source) (ctx : Context) (items : Items Node)
    (answer : Reply (List (Token × List Node))) : Reply (Items Node) :=
  match answer with
  | .fail why => .fail why
  | .hit pairs last tr =>
    match optReply last (namedCommaToken src ctx last) with
    | .fail why => .fail why
    | .hit tail next ending =>
      let values := items.values ++ (Node.missingType ctx items.span.stop :: (pairs.map Prod.snd).flatten)
      .hit ⟨⟨items.span.start, next⟩, values, tail.isSome⟩ next (tr.append ending)

private theorem collectTuple_cons (pairs : List (Token × List Node)) (last : Nat) (tr : Derivation) :
    collectTuple src ctx items (.hit ((t, [Node.missingType ctx t.span.stop]) :: pairs) last
      (Derivation.append {tokens := [t]} tr)) =
    prependReply {tokens := [t]} (collectTuple src ctx
      (pushArray items (Node.missingType ctx items.span.stop) t.span.stop true) (.hit pairs last tr)) := by
  simp only [collectTuple]
  cases optReply last (namedCommaToken src ctx last) <;>
    simp [pushArray, prependReply, Derivation.append]

private theorem eval_tupleComma :
    eval (owner := .tuple_type) src call ctx pos (tok .comma) = namedCommaToken src ctx pos := by
  rw [tok, eval, namedCommaToken]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases hk : t.kind = .comma <;> simp [hk]

private theorem eval_tuplePair (blocked : ∀ q, call .tuple_element ctx q = .fail (tuplePending d))
    (first : tupleSlot src ctx pos = .hole t) :
    eval src call ctx pos (.seq (tok .comma) tupleItem) =
      match tupleSlot src ctx t.span.stop with
      | .lexical e => .fail (.lexical e)
      | .strict offset => .fail (.syntaxError offset)
      | .element => .fail (tuplePending d)
      | .done => .fail .miss
      | .hole _ => .hit (t, [Node.missingType ctx t.span.stop]) t.span.stop {tokens := [t]} := by
  obtain ⟨hs, hk⟩ := tupleSlot_hole first
  rw [eval, eval_tupleComma, namedCommaToken, hs]
  simp only [ite_eq_left hk]
  rw [eval_tupleItem blocked]
  cases tupleSlot src ctx t.span.stop <;> rfl

private theorem eval_tupleGather
    (blocked : ∀ q, call .tuple_element ctx q = .fail (tuplePending d))
    (first : tupleSlot src ctx items.span.stop = .hole t)
    (enough : src.length - items.span.stop < fuel) :
    collectTuple src ctx items (gather (fun p => eval src call ctx p
      (.seq (tok .comma) tupleItem)) items.span.stop fuel) = tupleList src ctx d items fuel := by
  induction fuel generalizing items t with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨hs, hk⟩ := tupleSlot_hole first
    obtain ⟨step, hi⟩ := scan_progress hs (by rw [hk]; decide)
    have remaining : src.length - t.span.stop < fuel :=
      Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step hi) step)
        (Nat.le_of_lt_succ enough)
    rw [gather, tupleList, first]
    simp only [eval_tuplePair blocked first]
    let pushed := pushArray items (Node.missingType ctx items.span.stop) t.span.stop true
    cases next : tupleSlot src ctx t.span.stop with
    | hole c =>
      simp only [ite_eq_right (Nat.not_le_of_lt step)]
      rw [← ih (items := pushed) next remaining]
      simp only [pushed, pushArray]
      cases gather (fun p => eval src call ctx p (.seq (tok .comma) tupleItem)) t.span.stop fuel with
      | fail => rfl
      | hit => exact collectTuple_cons ..
    | done =>
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ remaining)
      | succ fuel =>
        rw [tupleList]
        simp only [pushArray, next, collectTuple, namedCommaToken, hs, ite_eq_left hk]
        rfl
    | _ =>
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ remaining)
      | succ fuel =>
        rw [tupleList]
        simp only [pushArray, next]
        cases d <;> rfl

theorem eval_tupleList (blocked : ∀ q, call .tuple_element ctx q = .fail (tuplePending d)) :
    compoundItems flattenTuple (eval src call ctx pos (.commaItems tupleItem true true)) =
      tupleList src ctx d (emptyArrayItems pos) (src.length - pos + 1) := by
  rw [eval_commaItems, Form.separated1, eval, eval, eval_tupleItem blocked]
  cases first : tupleSlot src ctx pos with
  | hole t =>
    dsimp only
    rw [eval, eval_many, ← eval_tupleGather (items := emptyArrayItems pos) (fuel := src.length - pos + 1) blocked first
      (Nat.lt_succ_self _)]
    simp only [emptyArrayItems]
    cases hg : gather (fun p => eval src call ctx p (.seq (tok .comma) tupleItem)) pos
        (src.length - pos + 1) with
    | fail why =>
      cases why
      case miss => exact False.elim (gather_committed hg)
      all_goals rfl
    | hit pairs last more =>
      simp only [Form.trailing, ↓reduceIte, eval_opt, eval_tupleComma, collectTuple]
      cases namedCommaToken src ctx last with
      | fail why => cases why <;> rfl
      | hit => rfl
  | _ =>
    rw [tupleList]
    simp only [emptyArrayItems, first]
    cases d <;> rfl

end Spec.TypeScript.Full
