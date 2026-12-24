import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.VariableAhead

namespace Spec.TypeScript.Full

open Initial

def forOfBinding (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => t.kind == .equal || t.kind == .semicolon || t.kind == .colon

def forResource (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwOf then forOfBinding src ctx t.span.stop
    else !t.precedingLineBreak && (NameRole.ordinary.accepts t.kind || t.kind == .leftBrace)

def forAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwVar then true
    else if t.kind = .kwLet then true
    else if t.kind = .kwConst then true
    else if t.kind = .kwUsing then forResource src ctx t.span.stop
    else if t.kind = .kwAwait then variableAllowed src ctx t.span.stop .awaitUsing
    else false

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private theorem for_scan_cases (src : Read.Input) (ctx : Context) (p : Nat) :
    (∃ e, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .error e) ∨ (∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok t) := by
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | error => exact .inl ⟨_, rfl⟩
  | ok => exact .inr ⟨_, rfl⟩

private theorem usingLook (seen : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (word : t.kind = .kwUsing) :
    lookReply pos (Doc.eval (owner := .for_binding) src.entry src.bytes call ctx pos (resourceLead true)) =
      if forResource src ctx t.span.stop then .hit () pos {} else .fail .miss := by
  simp only [resourceLead, ↓reduceIte, Doc.eval_map,
    eval_importToken (src := src) (k := .kwUsing) (by decide), eval_importToken (src := src) (k := .kwOf) (by decide),
    importToken, seen, ite_eq_left word, forResource, Doc.eval]
  rcases for_scan_cases src ctx t.span.stop with ⟨_, hs⟩ | ⟨next, hs⟩ <;> simp only [hs]
  · rfl
  · by_cases h : next.kind = .kwOf
    · simp only [h, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, forOfBinding, bindReply]
      rcases for_scan_cases src ctx next.span.stop with ⟨_, ha⟩ | ⟨after, ha⟩ <;> simp only [ha]
      · rfl
      · by_cases eq : (after.kind == .equal || after.kind == .semicolon ||
          after.kind == .colon) = true <;> simp only [eq, ↓reduceIte] <;> rfl
    · simp only [ite_eq_right h, show (next.kind == .kwOf) = false by simp [h],
        Bool.true_and, Bool.not_false, Bool.and_true]
      cases (!next.precedingLineBreak &&
        (NameRole.ordinary.accepts next.kind || next.kind == .leftBrace)) <;> rfl

private theorem awaitLook (seen : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    lookReply pos (Doc.eval (owner := .for_binding) src.entry src.bytes call ctx pos awaitUsingLead) =
      if (if t.kind = .kwAwait then variableAllowed src ctx t.span.stop .awaitUsing else false)
        then .hit () pos {} else .fail .miss := by
  have eq := eval_variableLook (src := src) (ctx := ctx) (call := call) (pos := pos)
    (r := .for_binding) .awaitUsing
  rw [Doc.eval_look] at eq
  rw [show awaitUsingLead (r := .for_binding) = DeclarationKind.awaitUsing.lead by rfl, eq]
  simp only [variableAhead_eq, variableMatches, seen, DeclarationKind.keyword]
  rfl

theorem eval_forAhead :
    Doc.eval src.entry src.bytes call ctx pos (.look forDeclarationLead) =
      if forAhead src ctx pos then .hit () pos {} else .fail .miss := by
  simp only [forAhead, forDeclarationLead, Doc.eval_look, Doc.eval_choice, eval_importToken (src := src) (k := .kwVar)
    (by decide), eval_importToken (src := src) (k := .kwLet) (by decide),
    eval_importToken (src := src) (k := .kwConst) (by decide), importToken]
  rcases for_scan_cases src ctx pos with ⟨_, seen⟩ | ⟨word, seen⟩ <;> simp only [seen]
  · rfl
  · split
    · rfl
    split
    · rfl
    split
    · rfl
    simp only [choiceReply]
    by_cases h : word.kind = .kwUsing
    · have off : Doc.eval (owner := .for_binding) src.entry src.bytes call ctx pos awaitUsingLead = .fail .miss := by
        simp [awaitUsingLead, Doc.eval_map, Doc.eval_seq, eval_importToken (src := src) (k := .kwAwait) (by decide),
          importToken, seen, h, bindReply]
      rw [ite_eq_left h, off, ← usingLook (call := call) seen h]
      cases Doc.eval (owner := .for_binding) src.entry src.bytes call ctx pos (resourceLead true) with
      | hit => rfl
      | fail why => cases why <;> rfl
    have off : Doc.eval (owner := .for_binding) src.entry src.bytes call ctx pos (resourceLead true) = .fail .miss := by
      simp only [resourceLead, Doc.eval_map, Doc.eval_seq, eval_importToken (src := src) (k := .kwUsing) (by decide),
        importToken, seen, ite_eq_right h]
      rfl
    rw [ite_eq_right h, off]
    exact awaitLook seen

end Spec.TypeScript.Full
