import Spec.TypeScript.Full.CommaAfterRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx outer : Context} {pos start stop : Nat}
  {tr : Derivation} {r : Rule} {values : List Node} {items done : Items Node}
  {element : Nat → Reply Node}

private def commaRest (src : Source) (ctx : Context) (pos start : Nat) (values : List Node)
    (element : Nat → Reply Node) : Reply (Items Node) :=
  match gather (commaPair src ctx element) pos (src.length - pos + 1) with
  | .fail why => .fail why
  | .hit pairs last more =>
    match optReply last (namedCommaToken src ctx last) with
    | .fail why => .fail why
    | .hit trailing next ending =>
      .hit ⟨⟨start, next⟩, values ++ pairs.map Prod.snd, trailing.isSome⟩ next (more.append ending)

def commaItemsTail (src : Source) (ctx : Context) (items : Items Node)
    (element : Nat → Reply Node) : Reply (Items Node) :=
  match element items.span.stop with
  | .fail .miss => .hit items items.span.stop {}
  | .fail why => .fail why
  | .hit v q first =>
    prependReply first (commaRest src ctx q items.span.start (items.values ++ [v]) element)

private theorem commaRest_committed : commaRest src ctx pos start values element ≠ .fail .miss := by
  unfold commaRest
  cases hg : gather (commaPair src ctx element) pos (src.length - pos + 1) with
  | fail why =>
    cases why <;> simp
    exact gather_committed hg
  | hit pairs last more =>
    dsimp only
    cases namedCommaToken src ctx last with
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
      match namedCommaReply src ctx pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, values, false⟩ pos {}
      | .fail why => .fail why
      | .hit _ q first =>
        prependReply first (commaItemsTail src ctx ⟨⟨start, q⟩, values, true⟩ element) := by
  rw [commaRest, gather, commaPair, namedCommaReply]
  cases hc : namedCommaToken src ctx pos with
  | fail why => cases why <;> simp [hc, optReply, Derivation.append]
  | hit token q first =>
    simp only [commaItemsTail]
    cases he : element q with
    | fail why => cases why <;> simp [hc, optReply, prependReply, Derivation.append]
    | hit v next rest =>
      have step := namedCommaToken_progress hc
      have child := progress step.2 he
      have lt := Nat.lt_of_lt_of_le step.1 child.1
      have enough := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt child.2) lt
      simp only [ite_eq_right (Nat.not_le_of_lt lt), commaRest, commaGather_rebase progress enough]
      cases gather (commaPair src ctx element) next (src.length - next + 1) with
      | fail => rfl
      | hit pairs last more =>
        dsimp only
        cases optReply last (namedCommaToken src ctx last)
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
    cases namedCommaReply src ctx q with
    | fail why => cases why <;> simp [pushArray, prependReply, Derivation.append]
    | hit => exact prependReply_append ..

private theorem eval_commaToken (same : ctx.mode = outer.mode) :
    eval (owner := r) src call ctx pos (tok .comma) = namedCommaToken src outer pos := by
  rw [tok, eval, namedCommaToken, same]
  cases scan src pos .normal outer.mode with
  | error => rfl
  | ok t => by_cases hk : t.kind = .comma <;> simp [hk]

private theorem eval_commaPairs (item : Body r Node) (same : ctx.mode = outer.mode) :
    eval src call ctx pos (.many (.seq (tok .comma) item)) =
      gather (commaPair src outer (fun q => eval src call ctx q item)) pos (src.length - pos + 1) := by
  rw [eval_many]
  have step : (fun q => eval src call ctx q (.seq (tok .comma) item)) =
      commaPair src outer (fun q => eval src call ctx q item) := by
    funext q
    rw [eval, eval_commaToken same, commaPair]
    cases namedCommaToken src outer q with
    | fail => rfl
    | hit _ p _ =>
      dsimp only
      cases eval src call ctx p item <;> rfl
  rw [step]

theorem eval_commaItemsTail (item : Body r Node) (same : ctx.mode = outer.mode) :
    eval src call ctx pos (.commaItems item true true) =
      commaItemsTail src outer (emptyArrayItems pos) (fun q => eval src call ctx q item) := by
  rw [eval_commaItems, Form.separated1, eval, eval, commaItemsTail]
  simp only [emptyArrayItems]
  cases eval src call ctx pos item with
  | fail why => cases why <;> rfl
  | hit v q first =>
    dsimp only
    rw [eval, eval_commaPairs item same, commaRest]
    cases hg : gather (commaPair src outer (fun p => eval src call ctx p item)) q
        (src.length - q + 1) with
    | fail why =>
      cases why
      case miss => exact False.elim (gather_committed hg)
      all_goals rfl
    | hit pairs last more =>
      simp only [Form.trailing, ↓reduceIte, eval_opt, eval_commaToken same]
      cases namedCommaToken src outer last with
      | fail why => cases why <;> rfl
      | hit => rfl

end Spec.TypeScript.Full
