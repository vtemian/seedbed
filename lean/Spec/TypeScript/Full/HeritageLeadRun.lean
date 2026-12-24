import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Rules.Heritage
import Spec.TypeScript.Full.TypeFollowEval

namespace Spec.TypeScript.Full

open Initial

def heritageOrdinary (ctx : Context) (k : TokenKind) : Bool :=
  k != .leftBrace && k != .kwImplements && k != .privateIdentifier &&
    k != .at && (k == .kwImport || primaryLead ctx k)

def heritageBoundary (k : TokenKind) : Bool :=
  k != .comma && k != .leftBrace && k != .kwExtends && k != .kwImplements

def heritageObject (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => true
  | .ok t =>
    if t.kind = .rightBrace then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error _ => true
      | .ok after => !heritageBoundary after.kind
    else true

def heritageName (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => true
  | .ok t => !startsExpressionAt src ctx t

def heritageStartReply (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Unit :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if heritageOrdinary ctx t.kind then .hit () pos {}
    else if t.kind = .leftBrace then
      if heritageObject src ctx t.span.stop then .hit () pos {} else .fail .miss
    else if t.kind = .kwImplements then
      if heritageName src ctx t.span.stop then .hit () pos {} else .fail .miss
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

private theorem heritage_object :
    Doc.eval (owner := .heritage_element) src.entry src.bytes call ctx pos
      (.negative (.seq (.tok .normal .rightBrace) (.guard (fun _ t =>
        t.kind != .comma && t.kind != .leftBrace && t.kind != .kwExtends && t.kind != .kwImplements)
        (.peek .normal)))) =
      if heritageObject src ctx pos then .hit () pos {} else .fail .miss := by
  rw [Doc.eval_negative, Doc.eval, Doc.eval, heritageObject]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases brace : t.kind = .rightBrace
    case neg => simp [brace, negativeReply]
    have ne : t.kind ≠ .eof := by rw [brace]; decide
    simp only [ite_eq_left (And.intro brace ne), ite_eq_left brace, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => rfl
    | ok after =>
      simp only
      have check := Bool.eq_false_or_eq_true (heritageBoundary after.kind)
      rcases check with h | h <;>
        simp only [heritageBoundary] at h <;> simp only [heritageBoundary, h] <;> rfl

private theorem heritage_name :
    Doc.eval (owner := .heritage_element) src.entry src.bytes call ctx pos (.negative expressionStart) =
      if heritageName src ctx pos then .hit () pos {} else .fail .miss := by
  rw [Doc.eval_negative, heritageName]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp only [expressionStart, Doc.eval, hs] <;> rfl
  | ok t =>
    rw [expressionStart_result hs]
    simp only
    rcases Bool.eq_false_or_eq_true (startsExpressionAt src ctx t) with h | h <;>
      simp only [h] <;> rfl

theorem eval_heritageStart :
    Doc.eval src.entry src.bytes call ctx pos heritageStart = heritageStartReply src ctx pos := by
  rw [heritageStart, Doc.eval, Doc.eval, Doc.eval, Doc.eval, heritageStartReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases ordinary : heritageOrdinary ctx t.kind = true
    · unfold heritageOrdinary at ordinary ⊢
      simp only [ite_eq_left ordinary]
    have miss := ordinary
    unfold heritageOrdinary at miss
    simp only [ite_eq_right ordinary, ite_eq_right miss, Doc.eval, tok, hs, heritage_name, heritage_object]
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
