import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEntryRun
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TupleChunkProgress

namespace Spec.TypeScript.Full

open Initial

def flattenTuple (items : Items (List Node)) : Items Node :=
  ⟨items.span, items.values.flatten, items.trailingComma⟩

def compoundItems {α : Type} (f : Items α → Items Node) : Reply (Items α) → Reply (Items Node)
  | .fail why => .fail why
  | .hit items stop tr => .hit (f items) stop tr

def tupleRest (src : Read.Input) (ctx : Context) (child : Nat → Reply Node)
    (start : Nat) (values : List Node) (pos : Nat) : Reply (Items Node) :=
  match gather (tuplePair src ctx child) pos (src.bytes.length - pos + 1) with
  | .fail why => .fail why
  | .hit pairs last rest =>
    match optReply last (Read.namedCommaToken src ctx last) with
    | .fail why => .fail why
    | .hit trailing next ending =>
      .hit ⟨⟨start, next⟩, values ++ (pairs.map Prod.snd).flatten, trailing.isSome⟩ next
        (rest.append ending)

def tupleList (src : Read.Input) (ctx : Context) (child : Nat → Reply Node)
    (items : Items Node) : Reply (Items Node) :=
  match tupleChunk src ctx child items.span.stop with
  | .fail .miss => .hit items items.span.stop {}
  | .fail why => .fail why
  | .hit vs q first =>
    prependReply first (tupleRest src ctx child items.span.start (items.values ++ vs) q)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {child : Nat → Reply Node} {items : Items Node} {values : List Node}

private theorem tupleRest_committed : tupleRest src ctx child start values pos ≠ .fail .miss := by
  unfold tupleRest
  cases hg : gather (tuplePair src ctx child) pos (src.bytes.length - pos + 1) with
  | fail why =>
    cases why <;> simp
    exact gather_committed hg
  | hit pairs last more =>
    dsimp only
    cases Read.namedCommaToken src ctx last with
    | fail why => cases why <;> simp [optReply]
    | hit => simp [optReply]

theorem tupleList_committed : tupleList src ctx child items ≠ .fail .miss := by
  unfold tupleList
  cases tupleChunk src ctx child items.span.stop with
  | fail why => cases why <;> simp
  | hit vs q first =>
    dsimp only
    cases hr : tupleRest src ctx child items.span.start (items.values ++ vs) q with
    | hit => simp [prependReply]
    | fail why =>
      cases why <;> simp [prependReply]
      exact tupleRest_committed hr

theorem tupleRest_step (growth : ArrayProgress src child) :
    tupleRest src ctx child start values pos =
      match Read.namedCommaReply src ctx pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, values, false⟩ pos {}
      | .fail why => .fail why
      | .hit _ q first => prependReply first
          (tupleList src ctx child ⟨⟨start, q⟩, values, true⟩) := by
  rw [tupleRest, gather, tuplePair, Read.namedCommaReply]
  cases hc : Read.namedCommaToken src ctx pos with
  | fail why => cases why <;> simp [hc, optReply, Derivation.append]
  | hit token q first =>
    simp only [tupleList]
    cases he : tupleChunk src ctx child q with
    | fail why => cases why <;> simp [hc, optReply, prependReply, Derivation.append]
    | hit vs next rest =>
      have step := Read.namedCommaToken_progress hc
      have range := tupleChunk_bounds growth step.2 he
      have lt := Nat.lt_of_lt_of_le step.1 range.1
      have enough := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt range.2) lt
      simp only [ite_eq_right (Nat.not_le_of_lt lt), tupleRest,
        tupleGather_rebase (tuplePairProgress growth) range.2 enough]
      cases gather (tuplePair src ctx child) next (src.bytes.length - next + 1) with
      | fail => rfl
      | hit pairs last more =>
        dsimp only
        cases optReply last (Read.namedCommaToken src ctx last)
          <;> simp [prependReply, Derivation.append]

private theorem eval_tupleComma :
    Doc.eval (owner := .tuple_type) src.entry src.bytes call ctx pos (tok .comma) = Read.namedCommaToken src ctx pos := by
  rw [tok, Doc.eval, Read.namedCommaToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .comma <;> simp [hk]

private theorem eval_tuplePairs :
    Doc.eval src.entry src.bytes call ctx pos (.many (.seq (tok .comma) tupleItem)) =
      gather (tuplePair src ctx (call .tuple_element ctx)) pos (src.bytes.length - pos + 1) := by
  rw [Doc.eval_many]
  have step : (fun q => Doc.eval src.entry src.bytes call ctx q (.seq (tok .comma) tupleItem)) =
      tuplePair src ctx (call .tuple_element ctx) := by
    funext q
    rw [Doc.eval, eval_tupleComma (src := src), tuplePair]
    cases Read.namedCommaToken src ctx q with
    | fail => rfl
    | hit token p first =>
      dsimp only
      rw [eval_tupleItem (src := src)]
      cases tupleChunk src ctx (call .tuple_element ctx) p <;> rfl
  rw [step]

theorem eval_tupleList :
    compoundItems flattenTuple (Doc.eval src.entry src.bytes call ctx pos (.commaItems tupleItem true true)) =
      tupleList src ctx (call .tuple_element ctx) (emptyArrayItems pos) := by
  rw [Doc.eval_commaItems, Form.separated1, Doc.eval, Doc.eval, eval_tupleItem (src := src), tupleList]
  simp only [emptyArrayItems]
  cases tupleChunk src ctx (call .tuple_element ctx) pos with
  | fail why => cases why <;> rfl
  | hit vs q first =>
    dsimp only
    rw [Doc.eval, eval_tuplePairs (src := src), tupleRest]
    cases hg : gather (tuplePair src ctx (call .tuple_element ctx)) q (src.bytes.length - q + 1) with
    | fail why =>
      cases why
      case miss => exact False.elim (gather_committed hg)
      all_goals rfl
    | hit pairs last more =>
      simp only [Form.trailing, ↓reduceIte, Doc.eval_opt, eval_tupleComma (src := src)]
      cases Read.namedCommaToken src ctx last with
      | fail why => cases why <;> rfl
      | hit => rfl

end Spec.TypeScript.Full
