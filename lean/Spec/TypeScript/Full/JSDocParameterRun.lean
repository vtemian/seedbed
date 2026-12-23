import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.TypeCloseRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def jsdocPending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .jsdoc_parameter_type

def jsdocLead (src : Source) (ctx : Context) (t : Token) : Bool :=
  if t.kind = .leftParen then typeAheadAt src ctx t
  else parameterOrTypeLead ctx t.kind || (t.kind == .minus && numberAhead src t.span.stop)

def jsdocParameterIssue (src : Source) (ctx : Context) (pos d : Nat) : Failure :=
  match scan src pos .normal ctx.mode with
  | .error e => .lexical e
  | .ok t =>
    if t.kind = .kwThis ∨ t.kind = .kwNew then
      match scan src t.span.stop .normal ctx.mode with
      | .error e => .lexical e
      | .ok next => if next.kind = .colon then jsdocPending d else .syntaxError next.span.start
    else if jsdocLead src ctx t then jsdocPending d else .miss

variable {src : Source} {ctx : Context} {pos d : Nat} {call : Call Value}
  {t : Token} {extra : Rule → Bool}

theorem jsdocPending_run (off : extra .jsdoc_parameter_type = false) :
    run (incremental extra) src d .jsdoc_parameter_type ctx pos = .fail (jsdocPending d) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem eval_jsdocParameterStart (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos jsdocParameterStart =
      if jsdocLead src ctx t then .hit () pos {} else .fail .miss := by
  rw [jsdocParameterStart, eval_choice, jsdocLead]
  by_cases hp : t.kind = .leftParen
  · have no : parameterOrTypeLead ctx .leftParen = false := by
      simp [parameterOrTypeLead, typeArgumentLead,
        show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
    rw [groupedTypeStart_result hs hp, ite_eq_left hp, typeAheadAt, ite_eq_left hp]
    cases groupedLeadAt src ctx t.span.stop (src.length - t.span.stop + 1) <;>
      simp [choiceReply, eval, signedTypeStart, tok, hs, hp, no, Failure.speculate]
  have hg : eval src call ctx pos (groupedTypeStart (r := .jsdoc_parameter)) = .fail .miss := by
    simp [groupedTypeStart, eval, tok, hs, hp, Failure.speculate]
  rw [hg, ite_eq_right hp]
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src t.span.stop <;> cases hl : parameterOrTypeLead ctx .minus <;>
      simp [choiceReply, signedTypeStart, eval, tok, hs, hm, hn, hl] <;> rfl
  cases hl : parameterOrTypeLead ctx t.kind <;>
    simp [choiceReply, signedTypeStart, eval, tok, hs, hm, hl] <;> rfl

private theorem named (label : Alternative .jsdoc_parameter) (kind : TokenKind)
    (active : enabled .jsdoc_parameter label ctx = true)
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = kind) (ne : kind ≠ .eof)
    (child : ∀ q, call .jsdoc_parameter_type ctx q = .fail (jsdocPending d)) :
    eval src call ctx pos (jsdocNamed label kind) = .fail
      (match scan src t.span.stop .normal ctx.mode with
       | .error e => Failure.lexical e
       | .ok next => if next.kind = .colon then jsdocPending d else .syntaxError next.span.start) := by
  rw [jsdocNamed, eval_tag, ite_eq_left active, eval_mapWithContext, eval, tok, eval, hs]
  have he : t.kind ≠ .eof := fun h => ne (hk.symm.trans h)
  simp only [ite_eq_left (And.intro hk he)]
  rw [eval, eval, eval_requiredRight (kind := .colon) (by decide)]
  cases scan src t.span.stop .normal ctx.mode with
  | error => rfl
  | ok next =>
    by_cases hc : next.kind = .colon
    · simp only [ite_eq_left hc, eval_ref, child]
      cases d <;> rfl
    · simp [hc, markReply]

private theorem named_miss (label : Alternative .jsdoc_parameter) (kind : TokenKind)
    (active : enabled .jsdoc_parameter label ctx = true)
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind ≠ kind) :
    eval src call ctx pos (jsdocNamed label kind) = .fail .miss := by
  simp [jsdocNamed, Form.mapWithContext, eval, tok, hs, hk, active]

theorem eval_jsdocParameter
    (child : ∀ q, call .jsdoc_parameter_type ctx q = .fail (jsdocPending d)) :
    eval src call ctx pos jsdocParameter = .fail (jsdocParameterIssue src ctx pos d) := by
  rw [jsdocParameter, eval_choice, jsdocParameterIssue]
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    rw [jsdocNamed, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval, hs]
    rfl
  | ok t =>
    by_cases ht : t.kind = .kwThis
    · rw [named ⟨"this", by decide⟩ .kwThis rfl hs ht (by decide) child]
      have chosen : t.kind = .kwThis ∨ t.kind = .kwNew := Or.inl ht
      simp only [ite_eq_left chosen]
      cases scan src t.span.stop .normal ctx.mode with
      | error => rfl
      | ok next =>
        by_cases hc : next.kind = .colon <;> cases d <;>
          simp [hc, choiceReply, jsdocPending]
    rw [named_miss ⟨"this", by decide⟩ .kwThis rfl hs ht, eval_choice]
    by_cases hn : t.kind = .kwNew
    · rw [named ⟨"new", by decide⟩ .kwNew rfl hs hn (by decide) child]
      have chosen : t.kind = .kwThis ∨ t.kind = .kwNew := Or.inr hn
      simp only [ite_eq_left chosen]
      cases scan src t.span.stop .normal ctx.mode with
      | error => rfl
      | ok next =>
        by_cases hc : next.kind = .colon <;> cases d <;>
          simp [hc, choiceReply, jsdocPending]
    rw [named_miss ⟨"new", by decide⟩ .kwNew rfl hs hn, eval_tag, ite_eq_left (by rfl),
      eval_mapWithContext,
      eval, eval_jsdocParameterStart hs]
    cases h : jsdocLead src ctx t <;> simp [h, ht, hn, child, eval_ref, choiceReply, markReply]

theorem run_incremental_jsdoc_parameter (d : Nat) (on : extra .jsdoc_parameter = true)
    (off : extra .jsdoc_parameter_type = false) :
    run (incremental extra) src (d + 1) .jsdoc_parameter ctx pos =
      .fail (jsdocParameterIssue src ctx pos d) := by
  rw [run, incremental_step (body := jsdocParameter) on rfl]
  exact eval_jsdocParameter (call := run (incremental extra) src d)
    (fun _ => jsdocPending_run off)

end Spec.TypeScript.Full
