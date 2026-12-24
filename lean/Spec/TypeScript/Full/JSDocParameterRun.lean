import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.TypeCloseRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def jsdocPending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .jsdoc_parameter_type

def jsdocLead (src : Read.Input) (ctx : Context) (t : Token) : Bool :=
  if t.kind = .leftParen then typeAheadAt src ctx t
  else parameterOrTypeLead ctx t.kind ||
    (t.kind == .minus && numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop))

def jsdocParameterIssue (src : Read.Input) (ctx : Context) (pos d : Nat) : Failure :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .lexical e
  | .ok t =>
    if t.kind = .kwThis ∨ t.kind = .kwNew then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error e => .lexical e
      | .ok next => if next.kind = .colon then jsdocPending d else .syntaxError next.span.start
    else if jsdocLead src ctx t then jsdocPending d else .miss

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {t : Token} {extra : Rule → Bool}

theorem jsdocPending_run (off : extra .jsdoc_parameter_type = false) :
    Read.run (incremental extra) src d .jsdoc_parameter_type ctx pos = .fail (jsdocPending d) := by
  rw [Read.incremental_pending rfl off]
  cases d <;> rfl

theorem eval_jsdocParameterStart (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameterStart =
      if jsdocLead src ctx t then .hit () pos {} else .fail .miss := by
  rw [jsdocParameterStart, Doc.eval_choice, jsdocLead]
  by_cases hp : t.kind = .leftParen
  · have no : parameterOrTypeLead ctx .leftParen = false := by
      simp [parameterOrTypeLead, typeArgumentLead,
        show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
    rw [groupedTypeStart_result (src := src) hs hp, ite_eq_left hp, typeAheadAt, ite_eq_left hp]
    cases groupedLeadAt src ctx t.span.stop (src.bytes.length - t.span.stop + 1) <;>
      simp [choiceReply, Doc.eval, signedTypeStart, tok, hs, hp, no, Failure.speculate]
  have hg : Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .jsdoc_parameter)) = .fail .miss := by
    simp [groupedTypeStart, Doc.eval, tok, hs, hp, Failure.speculate]
  rw [hg, ite_eq_right hp]
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop) <;>
      cases hl : parameterOrTypeLead ctx .minus <;>
        simp [choiceReply, signedTypeStart, Doc.eval, tok, hs, hm, hn, hl] <;> rfl
  cases hl : parameterOrTypeLead ctx t.kind <;>
    simp [choiceReply, signedTypeStart, Doc.eval, tok, hs, hm, hl] <;> rfl

private theorem named (label : Alternative .jsdoc_parameter) (kind : TokenKind)
    (active : enabled .jsdoc_parameter label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = kind) (ne : kind ≠ .eof)
    (child : ∀ q, call .jsdoc_parameter_type ctx q = .fail (jsdocPending d)) :
    Doc.eval src.entry src.bytes call ctx pos (jsdocNamed label kind) = .fail
      (match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
       | .error e => Failure.lexical e
       | .ok next => if next.kind = .colon then jsdocPending d else .syntaxError next.span.start) := by
  rw [jsdocNamed, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, hs]
  have he : t.kind ≠ .eof := fun h => ne (hk.symm.trans h)
  simp only [ite_eq_left (And.intro hk he)]
  rw [Doc.eval, Doc.eval, eval_requiredRight (src := src) (kind := .colon) (by decide)]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => rfl
  | ok next =>
    by_cases hc : next.kind = .colon
    · simp only [ite_eq_left hc, Doc.eval_ref, child]
      cases d <;> rfl
    · simp [hc, markReply]

private theorem named_miss (label : Alternative .jsdoc_parameter) (kind : TokenKind)
    (active : enabled .jsdoc_parameter label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind ≠ kind) :
    Doc.eval src.entry src.bytes call ctx pos (jsdocNamed label kind) = .fail .miss := by
  simp [jsdocNamed, Form.mapWithContext, Doc.eval, tok, hs, hk, active]

theorem eval_jsdocParameter
    (child : ∀ q, call .jsdoc_parameter_type ctx q = .fail (jsdocPending d)) :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameter = .fail (jsdocParameterIssue src ctx pos d) := by
  rw [jsdocParameter, Doc.eval_choice, jsdocParameterIssue]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [jsdocNamed, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, hs]
    rfl
  | ok t =>
    by_cases ht : t.kind = .kwThis
    · rw [named (src := src) ⟨"this", by decide⟩ .kwThis rfl hs ht (by decide) child]
      have chosen : t.kind = .kwThis ∨ t.kind = .kwNew := Or.inl ht
      simp only [ite_eq_left chosen]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => rfl
      | ok next =>
        by_cases hc : next.kind = .colon <;> cases d <;>
          simp [hc, choiceReply, jsdocPending]
    rw [named_miss (src := src) ⟨"this", by decide⟩ .kwThis rfl hs ht, Doc.eval_choice]
    by_cases hn : t.kind = .kwNew
    · rw [named (src := src) ⟨"new", by decide⟩ .kwNew rfl hs hn (by decide) child]
      have chosen : t.kind = .kwThis ∨ t.kind = .kwNew := Or.inr hn
      simp only [ite_eq_left chosen]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => rfl
      | ok next =>
        by_cases hc : next.kind = .colon <;> cases d <;>
          simp [hc, choiceReply, jsdocPending]
    rw [named_miss (src := src) ⟨"new", by decide⟩ .kwNew rfl hs hn, Doc.eval_tag, ite_eq_left (by rfl),
      Doc.eval_mapWithContext,
      Doc.eval, eval_jsdocParameterStart (src := src) hs]
    cases h : jsdocLead src ctx t <;> simp [h, ht, hn, child, Doc.eval_ref, choiceReply, markReply]

theorem run_incremental_jsdoc_parameter (d : Nat) (on : extra .jsdoc_parameter = true)
    (off : extra .jsdoc_parameter_type = false) :
    Read.run (incremental extra) src (d + 1) .jsdoc_parameter ctx pos =
      .fail (jsdocParameterIssue src ctx pos d) := by
  rw [Read.incremental_step (body := jsdocParameter) on rfl (by decide), Read.eval]
  exact eval_jsdocParameter (src := src) (call := Read.run (incremental extra) src d)
    (fun _ => jsdocPending_run off)

end Spec.TypeScript.Full
