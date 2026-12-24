import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ArrowDecisionRun
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeKeywordEval

namespace Spec.TypeScript.Full

open Initial

def delimitedTarget (generic : Bool) : Rule :=
  if generic then .generic_arrow_head else .parenthesized_head

def delimitedHeadIssue (src : Read.Input) (ctx : Context) (pos d : Nat) (isAsync generic : Bool) : Failure :=
  if d = 0 then .exhausted
  else if isAsync then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .lexical e
    | .ok kw =>
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then .syntaxError kw.span.start
      else .pending (delimitedTarget generic)
  else .pending (delimitedTarget generic)

def delimitedIssue (src : Read.Input) (ctx : Context) (pos d : Nat) (isAsync generic : Bool) : Failure :=
  match arrowDecisionReply src ctx pos isAsync generic with
  | .fail why => why
  | .hit .declined _ _ => .miss
  | .hit .possible _ _ => (delimitedHeadIssue src ctx pos d isAsync generic).speculate
  | .hit .definite _ _ => delimitedHeadIssue src ctx pos d isAsync generic

variable {src : Read.Input} {ctx : Context} {pos d stop : Nat} {tr : Derivation}
  {isAsync generic : Bool} {v : ArrowDecision}

theorem delimitedHeadIssue_committed :
    delimitedHeadIssue src ctx pos d isAsync generic ≠ .miss := by
  unfold delimitedHeadIssue
  split
  · intro h; cases h
  split
  · cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => intro h; cases h
    | ok kw =>
      dsimp only
      split <;> intro h <;> cases h
  · intro h; cases h

theorem arrowProbe_opener {item : ScanResult}
    (hit : arrowProbeReply src ctx pos generic item = .hit v stop tr) :
    ∃ left, item = .ok left ∧ left.kind = (if generic then .less else .leftParen) := by
  cases item with
  | error => cases hit
  | ok left =>
    by_cases valid : left.kind = (if generic then .less else .leftParen)
    · exact ⟨left, rfl, valid⟩
    · rw [arrowProbeReply, ite_eq_right valid] at hit
      contradiction

theorem asyncArrow_opener (hit : arrowDecisionReply src ctx pos true generic = .hit v stop tr) :
    ∃ kw left,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwAsync ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal = .ok left ∧ left.precedingLineBreak = false ∧
      left.kind = (if generic then .less else .leftParen) := by
  simp only [arrowDecisionReply, ↓reduceIte] at hit
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [hs] at hit
  | ok kw =>
    by_cases hk : kw.kind = .kwAsync
    case neg => simp [hs, hk] at hit
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => simp [hs, hk, hn] at hit
    | ok left =>
      cases hl : left.precedingLineBreak
      case true => simp [hs, hk, hn, hl] at hit
      simp only [hs, ite_eq_left hk, hn, hl, Bool.false_eq_true, ↓reduceIte] at hit
      obtain ⟨other, eq, kind⟩ := arrowProbe_opener hit
      have same : left = other := by cases eq; rfl
      subst other
      exact ⟨kw, left, rfl, hk, hn, hl, kind⟩

end Spec.TypeScript.Full
