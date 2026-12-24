import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ModifierEval
import Spec.TypeScript.Full.TypeMemberEval

namespace Spec.TypeScript.Full

open Initial

def memberDirect (k : TokenKind) : Bool :=
  k == .leftParen || k == .less || k == .kwGet || k == .kwSet

def memberLiteral (t : Token) : Bool :=
  propertyWord t || t.kind == .stringLiteral || t.kind == .numericLiteral || t.kind == .bigIntLiteral

def memberLast (src : Read.Input) (ctx : Context) (seen : Bool) (t : Token) : Bool :=
  if memberLiteral t then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | .error _ => false
    | .ok after => afterMemberName after
  else t.kind == .leftBracket || (seen && afterMemberName t)

def memberWords (src : Read.Input) (ctx : Context) (seen : Bool) (pos : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error _ => false
    | .ok t =>
      if (modifierSelect t.kind).isSome then memberWords src ctx true t.span.stop fuel
      else memberLast src ctx seen t

def memberLook (src : Read.Input) (ctx : Context) (seen : Bool) (pos fuel : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => (!seen && memberDirect t.kind) || memberWords src ctx seen pos fuel

def memberAhead (src : Read.Input) (ctx : Context) (pos : Nat) :=
  memberLook src ctx false pos (src.bytes.length - pos + 1)

def tokenChoice (accept : Token → Bool) (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if accept t then .hit t t.span.stop {tokens := [t]} else .fail .miss

variable {src : Read.Input} {call : Call Value} {r : Rule} {ctx : Context} {pos start : Nat}

theorem eval_modifierToken :
    Doc.eval src.entry src.bytes call ctx pos (modifierToken (r := r)) =
      tokenChoice (fun t => (modifierSelect t.kind).isSome) src ctx pos := by
  have eq (k : TokenKind) :
      (NameRole.property.accepts k && k != .eof &&
        (staticModifier :: modifierKeywords).any (fun leaf => leaf.token == k)) =
        (modifierSelect k).isSome := by
    have allowed : ∀ x ∈ modifierKeywords ++ [staticModifier],
        NameRole.property.accepts x.token = true := by decide +kernel
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq,
      Option.isSome_iff_exists, modifierSelect_some, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, x, h, rfl⟩
      exact ⟨x, h.symm, rfl⟩
    · rintro ⟨x, h, rfl⟩
      have ha := allowed x (by simpa using h)
      exact ⟨⟨ha, NameRole.accepts_ne_eof ha⟩, x, h.symm, rfl⟩
  rw [modifierToken, Doc.eval, Doc.eval, tokenChoice]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    rw [← eq]
    by_cases accept : NameRole.property.accepts t.kind = true
    · simp [accept, NameRole.accepts_ne_eof accept, jsxEscape]
    · simp [accept]

theorem eval_literalPropertyToken :
    Doc.eval src.entry src.bytes call ctx pos (literalPropertyToken (r := r)) = tokenChoice memberLiteral src ctx pos := by
  simp only [literalPropertyToken, tok, Doc.eval, tokenChoice]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    unfold memberLiteral propertyWord
    by_cases h : NameRole.property.accepts t.kind = true
    · simp [h, NameRole.accepts_ne_eof h, jsxEscape]
    · simp only [h, Bool.or_false]
      cases t.kind <;> rfl

def wordsResult (src : Read.Input) (ctx : Context) (start : Nat) (seen : Bool) :
    Reply (List Token) → Reply Unit
  | .fail why => .fail why.speculate
  | .hit xs p _ =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | .error _ => .fail .miss
    | .ok t =>
      if memberLast src ctx (seen || !xs.isEmpty) t then .hit () start {} else .fail .miss

theorem wordsResult_eq (seen : Bool) (fuel : Nat) (room : src.bytes.length - pos < fuel) :
    wordsResult src ctx start seen
      (gather (fun p => tokenChoice (fun t => (modifierSelect t.kind).isSome) src ctx p) pos fuel) =
      if memberWords src ctx seen pos fuel then .hit () start {} else .fail .miss := by
  induction fuel generalizing pos seen with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    rw [gather, tokenChoice, memberWords]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t =>
      dsimp only
      by_cases hm : (modifierSelect t.kind).isSome = true
      case neg => simp [wordsResult, hs, hm]
      ·
        have ne : t.kind ≠ .eof := by intro h; rw [h] at hm; contradiction
        have step := Read.scan_progress (src := src) hs ne
        have bound := Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1)
          (Nat.le_of_lt_succ room)
        simp only [hm, ↓reduceIte, ite_eq_right (Nat.not_le.mpr step.1)]
        rw [← ih true bound]
        cases gather (fun p => tokenChoice (fun t => (modifierSelect t.kind).isSome) src ctx p)
          t.span.stop fuel <;> simp [wordsResult]

end Spec.TypeScript.Full
