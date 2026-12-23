import Spec.TypeScript.Full.CallableRun
import Spec.TypeScript.Full.QueryRecovery
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.TypeQueryEval

namespace Spec.TypeScript.Full

open Initial

def queryNameReply (src : Source) (ctx : Context) (pos d : Nat) (next : Token) : Reply Node :=
  if ctx.flags.typeProbe && !propertyWord next then
    queryRecovery src ctx pos d (Node.missingType ctx pos) (src.length - pos + 1)
  else requiredPropertyReply src ctx pos (run grammar src d .entity_name ctx pos)

def queryHeadReply (src : Source) (ctx : Context) (pos d : Nat) : Reply (Token × Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwTypeof then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match scan src kw.span.stop .normal ctx.mode with
        | .error e => .fail (.lexical e)
        | .ok next =>
          if next.kind = .kwImport then .fail .miss else
          match queryNameReply src ctx kw.span.stop d next with
          | .fail why => .fail why
          | .hit name stop tr => .hit (kw, name) stop
              ⟨kw :: tr.tokens, ⟨.type_query, "name", pos, stop⟩ :: tr.marks⟩
    else .fail .miss

def typeQueryReply (src : Source) (ctx : Context) (pos d : Nat)
    (args : Nat → Reply Delimited) : Reply Node :=
  match queryHeadReply src ctx pos d with
  | .fail why => .fail why
  | .hit (kw, name) q first => namedTypeFinish ctx true kw.span.start name q first
      (namedTypeArguments src ctx true q (args q))

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat}
  {extra : Rule → Bool} {next : Token}

theorem queryName_committed : queryNameReply src ctx pos d next ≠ .fail .miss := by
  rw [queryNameReply]
  split
  · exact queryRecovery_committed
  · exact requiredProperty_committed _

theorem queryName_bounds {value : Node} {stop : Nat} {tr : Derivation}
    (hi : pos ≤ src.length) (hit : queryNameReply src ctx pos d next = .hit value stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  rw [queryNameReply] at hit
  split at hit
  · exact queryRecovery_bounds hi hit
  · have bounds := Ranks.run_progress grammar_checked (r := .entity_name) rfl hi
      (requiredProperty_hit hit)
    exact ⟨Nat.le_of_lt bounds.1, bounds.2⟩

private theorem eval_queryName (hs : scan src pos .normal ctx.mode = .ok next) :
    eval src (run (incremental extra) src d) ctx pos
      (.choice missingQueryName (requiredProperty (.ref .entity_name))) =
        queryNameReply src ctx pos d next := by
  rw [eval_choice, eval_missingQueryName hs, eval_requiredProperty, eval_ref,
    incremental_entity_name, queryNameReply]
  split
  · exact callable_choice queryRecovery_committed
  · rfl

private theorem eval_queryHead :
    eval src (run (incremental extra) src d) ctx pos typeQueryHead =
      queryHeadReply src ctx pos d := by
  rw [typeQueryHead, eval_tag, ite_eq_left (by rfl), eval,
    eval_typeKeyword .kwTypeof (by decide), queryHeadReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwTypeof
    case neg => simp [hk, markReply]
    simp only [ite_eq_left hk]
    by_cases bad : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp only [ite_eq_left bad]; rfl
    simp only [ite_eq_right bad]
    rw [eval, eval]
    cases hs : scan src kw.span.stop .normal ctx.mode with
    | error => simp [eval, hs, markReply]
    | ok t =>
      rw [peek_guard _ hs]
      by_cases hi : t.kind = .kwImport
      · simp [hi, markReply]
      have lead : (t.kind != .kwImport) = true := bne_iff_ne.mpr hi
      simp only [ite_eq_left lead, ite_eq_right hi, eval_queryName hs]
      cases queryNameReply src ctx kw.span.stop d t <;> rfl

private theorem eval_queryArguments :
    eval src call ctx pos typeQueryArguments =
      markReply .type_query "arguments" pos
        (namedTypeArguments src ctx true pos (call .type_arguments ctx pos)) := by
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    rw [typeQueryArguments, eval_tag, ite_eq_left (by rfl)]
    simp [namedTypeArguments, hs, eval, markReply]
  | ok t =>
    rw [typeQueryArguments_result hs, namedTypeArguments, hs]
    simp only [namedTypeAttach, Bool.not_true, Bool.false_or]
    split <;> rfl

theorem run_incremental_type_query (d : Nat) (on : extra .type_query = true) :
    run (incremental extra) src (d + 1) .type_query ctx pos =
      typeQueryReply src ctx pos d (run (incremental extra) src d .type_arguments ctx) := by
  rw [run, incremental_step (body := typeQuery) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeQuery = _
  rw [typeQuery, eval_mapWithContext, eval, eval_queryHead, typeQueryReply]
  cases queryHeadReply src ctx pos d with
  | fail => rfl
  | hit pair q first =>
    obtain ⟨kw, name⟩ := pair
    simp only [eval_seq, eval_opt, eval_queryArguments, eval_here, namedTypeFinish,
      ↓reduceIte]
    cases optReply q (markReply .type_query "arguments" q
        (namedTypeArguments src ctx true q (run (incremental extra) src d .type_arguments ctx q))) <;>
      simp [bindReply, namedTypeNode, Derivation.append]

end Spec.TypeScript.Full
