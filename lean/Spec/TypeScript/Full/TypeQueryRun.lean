import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadMeta
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.CallableRun
import Spec.TypeScript.Full.QueryRecovery
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.TypeQueryEval

namespace Spec.TypeScript.Full

open Initial

def queryNameReply (src : Read.Input) (ctx : Context) (pos d : Nat) (next : Token) : Reply Node :=
  if ctx.flags.typeProbe && !propertyWord next then
    queryRecovery src ctx pos d (Node.missingType ctx pos) (src.bytes.length - pos + 1)
  else Read.requiredPropertyReply src ctx pos (Read.run grammar src d .entity_name ctx pos)

def queryHeadReply (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply (Token × Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwTypeof then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
        | .error e => .fail (.lexical e)
        | .ok next =>
          if next.kind = .kwImport then .fail .miss else
          match queryNameReply src ctx kw.span.stop d next with
          | .fail why => .fail why
          | .hit name stop tr => .hit (kw, name) stop
              ⟨kw :: tr.tokens, ⟨.type_query, "name", pos, stop⟩ :: tr.marks⟩
    else .fail .miss

def typeQueryReply (src : Read.Input) (ctx : Context) (pos d : Nat)
    (args : Nat → Reply Delimited) : Reply Node :=
  match queryHeadReply src ctx pos d with
  | .fail why => .fail why
  | .hit (kw, name) q first => namedTypeFinish ctx true kw.span.start name q first
      (namedTypeArguments src ctx true q (args q))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat}
  {extra : Rule → Bool} {next : Token}

theorem queryName_committed : queryNameReply src ctx pos d next ≠ .fail .miss := by
  rw [queryNameReply]
  split
  · exact queryRecovery_committed
  · exact Read.requiredProperty_committed _

theorem queryName_bounds {value : Node} {stop : Nat} {tr : Derivation}
    (hi : pos ≤ src.bytes.length) (hit : queryNameReply src ctx pos d next = .hit value stop tr) :
    pos ≤ stop ∧ stop ≤ src.bytes.length := by
  rw [queryNameReply] at hit
  split at hit
  · exact queryRecovery_bounds hi hit
  · have bounds := Read.run_progress grammar_checked (r := .entity_name) rfl hi
      (Read.requiredProperty_hit hit)
    exact ⟨Nat.le_of_lt bounds.1, bounds.2⟩

private theorem eval_queryName (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok next) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (.choice missingQueryName (requiredProperty (.ref .entity_name))) =
        queryNameReply src ctx pos d next := by
  rw [Doc.eval_choice, eval_missingQueryName (src := src) hs, Read.eval_requiredProperty (src := src), Doc.eval_ref,
    incremental_entity_name, queryNameReply]
  split
  · exact callable_choice queryRecovery_committed
  · rfl

private theorem eval_queryHead :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeQueryHead =
      queryHeadReply src ctx pos d := by
  rw [typeQueryHead, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval,
    Read.eval_typeKeyword (src := src) .kwTypeof (by decide), queryHeadReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwTypeof
    case neg => simp [hk, markReply]
    simp only [ite_eq_left hk]
    by_cases bad : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp only [ite_eq_left bad]; rfl
    simp only [ite_eq_right bad]
    rw [Doc.eval, Doc.eval]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => simp [Doc.eval, hs, markReply]
    | ok t =>
      rw [Doc.peek_guard _ hs]
      by_cases hi : t.kind = .kwImport
      · simp [hi, markReply]
      have lead : (t.kind != .kwImport) = true := bne_iff_ne.mpr hi
      simp only [ite_eq_left lead, ite_eq_right hi, eval_queryName (src := src) hs]
      cases queryNameReply src ctx kw.span.stop d t <;> rfl

private theorem eval_queryArguments :
    Doc.eval src.entry src.bytes call ctx pos typeQueryArguments =
      markReply .type_query "arguments" pos
        (namedTypeArguments src ctx true pos (call .type_arguments ctx pos)) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [typeQueryArguments, Doc.eval_tag, ite_eq_left (by rfl)]
    simp [namedTypeArguments, hs, Doc.eval, markReply]
  | ok t =>
    rw [typeQueryArguments_result hs, namedTypeArguments, hs]
    simp only [namedTypeAttach, Bool.not_true, Bool.false_or]
    split <;> rfl

theorem run_incremental_type_query (d : Nat) (on : extra .type_query = true) :
    Read.run (incremental extra) src (d + 1) .type_query ctx pos =
      typeQueryReply src ctx pos d (Read.run (incremental extra) src d .type_arguments ctx) := by
  rw [Read.incremental_step (body := typeQuery) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeQuery = _
  rw [typeQuery, Doc.eval_mapWithContext, Doc.eval, eval_queryHead (src := src), typeQueryReply]
  cases queryHeadReply src ctx pos d with
  | fail => rfl
  | hit pair q first =>
    obtain ⟨kw, name⟩ := pair
    simp only [Doc.eval_seq, Doc.eval_opt, eval_queryArguments (src := src), Doc.eval_here, namedTypeFinish,
      ↓reduceIte]
    cases optReply q (markReply .type_query "arguments" q
        (namedTypeArguments src ctx true q (Read.run (incremental extra) src d .type_arguments ctx q))) <;>
      simp [bindReply, namedTypeNode, Derivation.append]

end Spec.TypeScript.Full
