import Spec.TypeScript.Full.Rules.Heritage
import Spec.TypeScript.Full.TypeFollowEval

namespace Spec.TypeScript.Full

open Initial

def heritageOrdinary (ctx : Context) (k : TokenKind) : Bool :=
  k != .leftBrace && k != .kwImplements && k != .privateIdentifier &&
    k != .at && (k == .kwImport || primaryLead ctx k)

def heritageBoundary (k : TokenKind) : Bool :=
  k != .comma && k != .leftBrace && k != .kwExtends && k != .kwImplements

def heritageObject (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => true
  | .ok t =>
    if t.kind = .rightBrace then
      match scan src t.span.stop .normal ctx.mode with
      | .error _ => true
      | .ok after => !heritageBoundary after.kind
    else true

def heritageName (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => true
  | .ok t => !startsExpressionAt src ctx t

def heritageStartReply (src : Source) (ctx : Context) (pos : Nat) : Reply Unit :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if heritageOrdinary ctx t.kind then .hit () pos {}
    else if t.kind = .leftBrace then
      if heritageObject src ctx t.span.stop then .hit () pos {} else .fail .miss
    else if t.kind = .kwImplements then
      if heritageName src ctx t.span.stop then .hit () pos {} else .fail .miss
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

private theorem heritage_object :
    eval (owner := .heritage_element) src call ctx pos
      (.negative (.seq (.tok .normal .rightBrace) (.guard (fun _ t =>
        t.kind != .comma && t.kind != .leftBrace && t.kind != .kwExtends && t.kind != .kwImplements)
        (.peek .normal)))) =
      if heritageObject src ctx pos then .hit () pos {} else .fail .miss := by
  rw [eval_negative, eval, eval, heritageObject]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases brace : t.kind = .rightBrace
    case neg => simp [brace, negativeReply]
    have ne : t.kind ≠ .eof := by rw [brace]; decide
    simp only [ite_eq_left (And.intro brace ne), ite_eq_left brace, eval]
    cases scan src t.span.stop .normal ctx.mode with
    | error => rfl
    | ok after =>
      simp only
      have check := Bool.eq_false_or_eq_true (heritageBoundary after.kind)
      rcases check with h | h <;>
        simp only [heritageBoundary] at h <;> simp only [heritageBoundary, h] <;> rfl

private theorem heritage_name :
    eval (owner := .heritage_element) src call ctx pos (.negative expressionStart) =
      if heritageName src ctx pos then .hit () pos {} else .fail .miss := by
  rw [eval_negative, heritageName]
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    simp only [expressionStart, eval, hs] <;> rfl
  | ok t =>
    rw [expressionStart_result hs]
    simp only
    rcases Bool.eq_false_or_eq_true (startsExpressionAt src ctx t) with h | h <;>
      simp only [h] <;> rfl

theorem eval_heritageStart :
    eval src call ctx pos heritageStart = heritageStartReply src ctx pos := by
  rw [heritageStart, eval, eval, eval, eval, heritageStartReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases ordinary : heritageOrdinary ctx t.kind = true
    · unfold heritageOrdinary at ordinary ⊢
      simp only [ite_eq_left ordinary]
    have miss := ordinary
    unfold heritageOrdinary at miss
    simp only [ite_eq_right ordinary, ite_eq_right miss, eval, tok, hs, heritage_name, heritage_object]
    by_cases object : t.kind = .leftBrace
    · have ne : t.kind ≠ .kwImplements := by rw [object]; decide
      have valid : t.kind ≠ .eof := by rw [object]; decide
      simp only [ite_eq_left object, ite_eq_left (And.intro object valid),
        ite_eq_right (show ¬(t.kind = .kwImplements ∧ t.kind ≠ .eof) from fun h => ne h.1)]
      cases heritageObject src ctx t.span.stop <;> rfl
    by_cases name : t.kind = .kwImplements
    · have valid : t.kind ≠ .eof := by rw [name]; decide
      simp only [ite_eq_right object,
        ite_eq_right (show ¬(t.kind = .leftBrace ∧ t.kind ≠ .eof) from fun h => object h.1),
        ite_eq_left name, ite_eq_left (And.intro name valid)]
      cases heritageName src ctx t.span.stop <;> rfl
    simp [object, name, Failure.speculate]

end Spec.TypeScript.Full
