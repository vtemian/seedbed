import Proofs.Parser.SimpleStmtExpr
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def typeGuard : Slice U8 → Parser → Usize → Result Bool := fun source state pos => do
  let s ← lift (Array.to_slice (Array.make 4#usize [ 116#u8, 121#u8, 112#u8, 101#u8 ]))
  at_soft_keyword source state pos s

def importGuard : Slice U8 → Parser → Usize → Result Bool := fun _ state pos =>
  statement.starts_keyword_statement state pos .Import

theorem type_alias_eq : statement.type_alias_statement = guardPFn typeGuard statement.parse_type_alias := by
  funext src s pos x
  unfold statement.type_alias_statement guardPFn typeGuard
  simp [Std.bind_assoc]

theorem type_guard_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (s : Parser) (hg : Good toks s) : typeGuard src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.soft (Spec.Body.word "type"))) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.soft (Spec.Body.word "type"))) = some .fail) ⦄ := by
  unfold typeGuard
  step as ⟨w, hw⟩
  step with at_soft_keyword_iff toks src s pos w hg as ⟨b, hb⟩
  have hw' : w.val.map (fun u => u.val) = Spec.Body.word "type" := by
    rw [hw]
    simp [Array.to_slice, Spec.Body.word]
  rw [hw'] at hb
  by_cases hbt : b = true
  · left
    refine ⟨hbt, fun n => ?_⟩
    have := hb.mp hbt
    simp [cx, Spec.exec, Spec.aheadRes, this]
  · right
    have hbf : b = false := by simpa using hbt
    refine ⟨hbf, fun n => ?_⟩
    have : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "type") = false := by
      cases h : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "type")
      · rfl
      · exact absurd (hb.mpr h) hbt
    simp [cx, Spec.exec, Spec.aheadRes, this]

theorem import_guard_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (s : Parser) (hg : Good toks s) : importGuard src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.choice [.tok .KwImport, .tok .KwFrom])) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.choice [.tok .KwImport, .tok .KwFrom])) = some .fail) ⦄ := by
  have ht := hg.1
  unfold importGuard statement.starts_keyword_statement
  step with at_kind_spec s pos .KwImport (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b1, hb1⟩
  split
  · rename_i h1
    simp only [WP.spec_ok]
    left
    refine ⟨by simp, fun n => ?_⟩
    obtain ⟨hlt, hkk⟩ := hb1.mp h1
    have hk' := kindAt_of_at toks s pos.val .KwImport ht hlt hkk
    simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
  · rename_i h1
    have hk1 := kindAt_of_not_at toks s pos.val .KwImport ht (fun h => h1 (hb1.mpr h))
    step with at_kind_spec s pos .KwFrom (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b2, hb2⟩
    by_cases h2 : b2 = true
    · left
      refine ⟨h2, fun n => ?_⟩
      obtain ⟨hlt, hkk⟩ := hb2.mp h2
      have hk' := kindAt_of_at toks s pos.val .KwFrom ht hlt hkk
      simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
    · right
      have h2f : b2 = false := by simpa using h2
      refine ⟨h2f, fun n => ?_⟩
      have hk2 := kindAt_of_not_at toks s pos.val .KwFrom ht (fun h => h2 (hb2.mpr h))
      simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk2, hk1]

end seedbed_python.parser
