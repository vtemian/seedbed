import Proofs.Parser.OperatorInst
import Proofs.Parser.TLookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def augTable : List (token.TokenKind × tree.Operator) :=
  [(.PlusEqual, .Add), (.MinEqual, .Sub), (.StarEqual, .Mult), (.AtEqual, .MatMult),
    (.SlashEqual, .Div), (.PercentEqual, .Mod), (.AmperEqual, .BitAnd), (.VbarEqual, .BitOr),
    (.CircumflexEqual, .BitXor), (.LeftShiftEqual, .LShift), (.RightShiftEqual, .RShift),
    (.DoubleStarEqual, .Pow), (.DoubleSlashEqual, .FloorDiv)]

def augFn : List (token.TokenKind × tree.Operator) → PairFnT tree.Operator
  | [] => fun _ s _ _ => do
    let r ← parser.no_match tree.Operator
    ok (r, s)
  | (k, o) :: l => fun src s pos x => do
    let b ← parser.«at» s pos k
    if b
    then
      let i ← pos + 1#usize
      let r ← parser.matched o i
      ok (r, s)
    else augFn l src s pos x

theorem parse_augassign_eq : statement.parse_augassign = augFn augTable := by
  funext src s pos x
  unfold statement.parse_augassign augTable
  rfl

def augFind : List (token.TokenKind × tree.Operator) → token.TokenKind → Nat →
    Option (Nat × tree.Operator)
  | [], _, _ => none
  | (a, o) :: l, k, i => if a = k then some (i, o) else augFind l k (i + 1)

theorem aug_disc (a : token.TokenKind × tree.Operator) (ha : a ∈ augTable) (k' : token.TokenKind) :
    k'.read_discriminant = a.1.read_discriminant ↔ k' = a.1 := by
  simp only [augTable, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases k' <;> simp [token.TokenKind.read_discriminant]

theorem aug_rust (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser) (pos x : Usize)
    (ht : s.tokens = toks) (hp : pos.val < toks.val.length) :
    ∀ (l : List (token.TokenKind × tree.Operator)), (∀ a ∈ l, a ∈ augTable) → ∀ i : Nat,
    augFn l src s pos x ⦃ r s' => s' = s ∧
      match augFind l (toks.val[pos.val]'hp).kind i with
      | some (_, o) => ∃ i1 : Usize, i1.val = pos.val + 1 ∧ r = .Ok (some ⟨o, i1⟩)
      | none => r = .Ok none ⦄ := by
  intro l
  induction l with
  | nil =>
    intro _ i
    unfold augFn
    step*
    simp_all [augFind]
  | cons a l ih =>
    intro hl i
    obtain ⟨k0, o⟩ := a
    unfold augFn
    have hk := aug_disc (k0, o) (hl _ List.mem_cons_self)
    step with at_kind_spec s pos k0 hk as ⟨bb, hbb⟩
    split
    · rename_i hb
      obtain ⟨hlt, hkk⟩ := hbb.mp hb
      step as ⟨i1, hi1⟩
      step*
      subst ht
      have hkk' : (s.tokens.val[pos.val]'hp).kind = k0 := hkk
      simp [augFind, hkk']
      exact ⟨i1, hi1, by simp_all⟩
    · rename_i hb
      have hne : (toks.val[pos.val]'hp).kind ≠ k0 := by
        intro h
        exact hb (hbb.mpr ⟨by rw [ht]; exact hp, by subst ht; exact h⟩)
      have := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) (i + 1)
      refine WP.spec_mono this ?_
      rintro ⟨r, s1⟩ ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hne' : ¬ k0 = (toks.val[pos.val]'hp).kind := fun h => hne h.symm
      simp only [augFind, hne', ↓reduceIte]
      exact h2

end seedbed_python.parser
