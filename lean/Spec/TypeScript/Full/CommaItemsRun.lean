import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEntryRun
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CommaAfterRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx outer : Context} {pos start stop : Nat}
  {tr : Derivation} {r : Rule} {values : List Node} {items done : Items Node}
  {element : Nat → Reply Node}

private def commaRest (src : Read.Input) (ctx : Context) (pos start : Nat) (values : List Node)
    (element : Nat → Reply Node) : Reply (Items Node) :=
  match gather (commaPair src ctx element) pos (src.bytes.length - pos + 1) with
  | .fail why => .fail why
  | .hit pairs last more =>
    match optReply last (Read.namedCommaToken src ctx last) with
    | .fail why => .fail why
    | .hit trailing next ending =>
      .hit ⟨⟨start, next⟩, values ++ pairs.map Prod.snd, trailing.isSome⟩ next (more.append ending)

def commaItemsTail (src : Read.Input) (ctx : Context) (items : Items Node)
    (element : Nat → Reply Node) : Reply (Items Node) :=
  match element items.span.stop with
  | .fail .miss => .hit items items.span.stop {}
  | .fail why => .fail why
  | .hit v q first =>
    prependReply first (commaRest src ctx q items.span.start (items.values ++ [v]) element)

private theorem commaRest_committed : commaRest src ctx pos start values element ≠ .fail .miss := by
  unfold commaRest
  cases hg : gather (commaPair src ctx element) pos (src.bytes.length - pos + 1) with
  | fail why =>
    cases why <;> simp
    exact gather_committed hg
  | hit pairs last more =>
    dsimp only
    cases Read.namedCommaToken src ctx last with
    | fail why => cases why <;> simp [optReply]
    | hit => simp [optReply]

theorem commaItemsTail_committed : commaItemsTail src ctx items element ≠ .fail .miss := by
  unfold commaItemsTail
  cases element items.span.stop with
  | fail why => cases why <;> simp
  | hit v q first =>
    dsimp only
    cases hr : commaRest src ctx q items.span.start (items.values ++ [v]) element with
    | hit => simp [prependReply]
    | fail why =>
      cases why <;> simp [prependReply]
      exact commaRest_committed hr

theorem commaItemsTail_span (hit : commaItemsTail src ctx items element = .hit done stop tr) :
    done.span = ⟨items.span.start, stop⟩ := by
  unfold commaItemsTail at hit
  split at hit
  · cases hit
    rfl
  · contradiction
  · unfold commaRest at hit
    split at hit
    · cases hit
    split at hit
    · cases hit
    cases hit
    rfl

private theorem commaRest_step (progress : CommaProgress src element) :
    commaRest src ctx pos start values element =
      match Read.namedCommaReply src ctx pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, values, false⟩ pos {}
      | .fail why => .fail why
      | .hit _ q first =>
        prependReply first (commaItemsTail src ctx ⟨⟨start, q⟩, values, true⟩ element) := by
  rw [commaRest, gather, commaPair, Read.namedCommaReply]
  cases hc : Read.namedCommaToken src ctx pos with
  | fail why => cases why <;> simp [hc, optReply, Derivation.append]
  | hit token q first =>
    simp only [commaItemsTail]
    cases he : element q with
    | fail why => cases why <;> simp [hc, optReply, prependReply, Derivation.append]
    | hit v next rest =>
      have step := Read.namedCommaToken_progress hc
      have child := progress step.2 he
      have lt := Nat.lt_of_lt_of_le step.1 child.1
      have enough := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt child.2) lt
      simp only [ite_eq_right (Nat.not_le_of_lt lt), commaRest, commaGather_rebase progress enough]
      cases gather (commaPair src ctx element) next (src.bytes.length - next + 1) with
      | fail => rfl
      | hit pairs last more =>
        dsimp only
        cases optReply last (Read.namedCommaToken src ctx last)
          <;> simp [prependReply, Derivation.append]

theorem commaItemsTail_succ (progress : CommaProgress src element) :
    commaItemsTail src ctx items element =
      match element items.span.stop with
      | .fail .miss => .hit items items.span.stop {}
      | .fail why => .fail why
      | .hit v q first =>
        match commaAfterReply src ctx items v q with
        | .fail why => .fail why
        | .hit next _ more => prependReply (first.append more)
            (if next.trailingComma then commaItemsTail src ctx next element
              else .hit next next.span.stop {}) := by
  rw [commaItemsTail]
  cases element items.span.stop with
  | fail why => cases why <;> rfl
  | hit v q first =>
    dsimp only
    rw [commaRest_step progress, commaAfterReply]
    cases Read.namedCommaReply src ctx q with
    | fail why => cases why <;> simp [pushArray, prependReply, Derivation.append]
    | hit => exact prependReply_append ..

private theorem eval_commaToken (same : ctx.mode = outer.mode) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (tok .comma) = Read.namedCommaToken src outer pos := by
  rw [tok, Doc.eval, Read.namedCommaToken, same]
  cases Doc.Reader.scan ⟨outer.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .comma <;> simp [hk]

private theorem eval_commaPairs (item : Body r Node) (same : ctx.mode = outer.mode) :
    Doc.eval src.entry src.bytes call ctx pos (.many (.seq (tok .comma) item)) =
      gather (commaPair src outer (fun q => Doc.eval src.entry src.bytes call ctx q item)) pos (src.bytes.length - pos + 1) := by
  rw [Doc.eval_many]
  have step : (fun q => Doc.eval src.entry src.bytes call ctx q (.seq (tok .comma) item)) =
      commaPair src outer (fun q => Doc.eval src.entry src.bytes call ctx q item) := by
    funext q
    rw [Doc.eval, eval_commaToken (src := src) same, commaPair]
    cases Read.namedCommaToken src outer q with
    | fail => rfl
    | hit _ p _ =>
      dsimp only
      cases Doc.eval src.entry src.bytes call ctx p item <;> rfl
  rw [step]

theorem eval_commaItemsTail (item : Body r Node) (same : ctx.mode = outer.mode) :
    Doc.eval src.entry src.bytes call ctx pos (.commaItems item true true) =
      commaItemsTail src outer (emptyArrayItems pos) (fun q => Doc.eval src.entry src.bytes call ctx q item) := by
  rw [Doc.eval_commaItems, Form.separated1, Doc.eval, Doc.eval, commaItemsTail]
  simp only [emptyArrayItems]
  cases Doc.eval src.entry src.bytes call ctx pos item with
  | fail why => cases why <;> rfl
  | hit v q first =>
    dsimp only
    rw [Doc.eval, eval_commaPairs (src := src) item same, commaRest]
    cases hg : gather (commaPair src outer (fun p => Doc.eval src.entry src.bytes call ctx p item)) q
        (src.bytes.length - q + 1) with
    | fail why =>
      cases why
      case miss => exact False.elim (gather_committed hg)
      all_goals rfl
    | hit pairs last more =>
      simp only [Form.trailing, ↓reduceIte, Doc.eval_opt, eval_commaToken (src := src) same]
      cases Read.namedCommaToken src outer last with
      | fail why => cases why <;> rfl
      | hit => rfl

end Spec.TypeScript.Full
