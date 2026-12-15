import Proofs.Parser.LiteralPatternStep
import Proofs.Parser.SimpleStmtGuards
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def litStringsGuard : Slice U8 → Parser → Usize → Result Bool := fun _ state pos => do
  let b ← parser.«at» state pos token.TokenKind.String
  if b then ok true
  else do
    let b1 ← parser.«at» state pos token.TokenKind.FstringStart
    if b1 then ok true else parser.«at» state pos token.TokenKind.TstringStart

theorem literal_strings_eq : pattern.literal_strings = guardPFn litStringsGuard string.parse_strings := by
  funext src s pos x
  unfold pattern.literal_strings guardPFn litStringsGuard
  simp only [Std.bind_assoc]
  congr 1
  funext b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    congr 1
    funext b1
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp [bind_ok]
  · simp [bind_ok]

def litStringsAhead : Spec.Peg Spec.Rule := .choice [.tok .String, .tok .FstringStart, .tok .TstringStart]

theorem lit_strings_guard_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (s : Parser) (hg : Good toks s) : litStringsGuard src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead litStringsAhead) =
        some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead litStringsAhead) =
        some .fail) ⦄ := by
  have ht := hg.1
  unfold litStringsGuard
  step with at_kind_spec s pos .String (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b1, hb1⟩
  split
  · rename_i h1
    simp only [WP.spec_ok]
    left
    refine ⟨by simp, fun n => ?_⟩
    obtain ⟨hlt, hkk⟩ := hb1.mp h1
    have hk' := kindAt_of_at toks s pos.val .String ht hlt hkk
    simp [cx, litStringsAhead, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
  · rename_i h1
    have hk1 := kindAt_of_not_at toks s pos.val .String ht (fun h => h1 (hb1.mpr h))
    step with at_kind_spec s pos .FstringStart (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b2, hb2⟩
    split
    · rename_i h2
      simp only [WP.spec_ok]
      left
      refine ⟨by simp, fun n => ?_⟩
      obtain ⟨hlt, hkk⟩ := hb2.mp h2
      have hk' := kindAt_of_at toks s pos.val .FstringStart ht hlt hkk
      simp [cx, litStringsAhead, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
    · rename_i h2
      have hk2 := kindAt_of_not_at toks s pos.val .FstringStart ht (fun h => h2 (hb2.mpr h))
      step with at_kind_spec s pos .TstringStart (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨b3, hb3⟩
      by_cases h3 : b3 = true
      · left
        refine ⟨h3, fun n => ?_⟩
        obtain ⟨hlt, hkk⟩ := hb3.mp h3
        have hk' := kindAt_of_at toks s pos.val .TstringStart ht hlt hkk
        simp [cx, litStringsAhead, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
      · right
        have h3f : b3 = false := by simpa using h3
        refine ⟨h3f, fun n => ?_⟩
        have hk3 := kindAt_of_not_at toks s pos.val .TstringStart ht (fun h => h3 (hb3.mpr h))
        simp [cx, litStringsAhead, Spec.exec, Spec.execChoice, Spec.aheadRes, hk1, hk2, hk3]

theorem const_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (i : Nat) (pos x : Usize) (which : pattern.Singleton) (k : token.TokenKind)
    (lk : tree.LiteralKind) (c : Spec.Constant) (f : Nat)
    (hkd : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hnl : Spec.isLayoutKind k = false)
    (hc : constantOf lk = some c)
    (hfn : constantFn which = tokElse k (constProd lk) noMatchFn)
    (hr : Room toks) (hp : pos.val < toks.val.length)
    (hact : ∀ q j, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.tok j])) = .node (.constant c (Spec.extra (specToks toks) pos.val q))) :
    AltSpec st toks src seeds pos (constantFn which) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  rw [hfn]
  exact AltSpec.mono st toks src seeds pos _ x _ f
    (fun nodes t hit h => qt_to_act st toks src R i pos hp k _ hnl hact nodes t hit h)
    (tok_one_alt st toks src seeds pos x k hkd hnl (constProd lk) _ f hr hp (const_prod toks lk c hc))

def literalExprBody : RuleFn :=
  orElse pattern.signed_number_alone
    (orElse pattern.parse_complex_number
      (orElse pattern.literal_strings
        (orElse (constantFn .None) (orElse (constantFn .True) (constantFn .False)))))

theorem parse_literal_expr_eq : pattern.parse_literal_expr = viaDescend literalExprBody := by
  funext src s pos x
  unfold pattern.parse_literal_expr viaDescend literalExprBody orElse constantFn
  rfl

def leAlt2 : Spec.Peg Spec.Rule := .seq [.ahead litStringsAhead, .ref .strings]

theorem literal_expr_body (st : Spec.Stubs) : (Spec.grammar st).body .literal_expr =
    .choice ([signedAlone, passAlt .complex_number, leAlt2, .seq [.tok .KwNone], .seq [.tok .KwTrue]] ++
      [.seq [.tok .KwFalse]]) := rfl

theorem literal_expr_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .literal_expr = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem le_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p : Nat) :
    (∀ q v, (Spec.grammar st).action src toks .literal_expr p q (.alt 0 (.seq [.val (.node v), .empty])) =
      .node v) ∧
    (∀ q v, (Spec.grammar st).action src toks .literal_expr p q (.alt 1 (.seq [.val (.node v)])) =
      .node v) ∧
    (∀ q v, (Spec.grammar st).action src toks .literal_expr p q (.alt 2 (.seq [.empty, .val (.node v)])) =
      .node v) ∧
    (∀ q j, (Spec.grammar st).action src toks .literal_expr p q (.alt 3 (.seq [.tok j])) =
      .node (.constant .None (Spec.extra toks p q))) ∧
    (∀ q j, (Spec.grammar st).action src toks .literal_expr p q (.alt 4 (.seq [.tok j])) =
      .node (.constant .True (Spec.extra toks p q))) ∧
    (∀ q j, (Spec.grammar st).action src toks .literal_expr p q (.alt 5 (.seq [.tok j])) =
      .node (.constant .False (Spec.extra toks p q))) := by
  refine ⟨fun q v => ?_, fun q v => ?_, fun q v => ?_, fun q j => ?_, fun q j => ?_, fun q j => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.literalExprAction, Spec.passOn]

theorem literal_expr_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .signed_number pattern.parse_signed_number x)
    (hC : RuleSpec st toks src .complex_number pattern.parse_complex_number x)
    (hT : RuleSpec st toks src .strings string.parse_strings x) :
    RawSpec st toks src .literal_expr literalExprBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold literalExprBody
  rw [literal_strings_eq]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := le_actions st (specSrc src) (specToks toks) pos.val
  refine raw_of_alt st toks src seeds .literal_expr _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val signedAlone)
      (AltSpec.mono (Q' := fun nodes t hit => ActQ st (specSrc src) (specToks toks) .literal_expr pos.val nodes (.alt 0 t) hit) (Q := QV pos (fun v => .seq [.val (.node v), .empty])) st toks src seeds pos _ x _ _
        (fun nodes t hit ⟨v, htv, hmv, _⟩ => ⟨v, by rw [htv]; exact a0 _ v, hmv⟩)
        (by rw [signed_alone_eq]
            exact not_followed2_alt st toks src seeds pos x _ _ (SeedsFit.lower hfit (by decide)) he hp
              (by scalar_tac) hS))
      (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .complex_number))
        (AltSpec.mono (Q' := fun nodes t hit => ActQ st (specSrc src) (specToks toks) .literal_expr pos.val nodes (.alt 1 t) hit) (Q := QV pos (fun v => .seq [.val (.node v)])) st toks src seeds pos _ x _ _
          (fun nodes t hit ⟨v, htv, hmv, _⟩ => ⟨v, by rw [htv]; exact a1 _ v, hmv⟩)
          (ref_qv_alt st toks src seeds .complex_number _ pos x _ (by decide)
            (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hC))
        (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 2 _
          (cx_mono st (specSrc src) (specToks toks) pos.val leAlt2)
          (AltSpec.mono (Q' := fun nodes t hit => ActQ st (specSrc src) (specToks toks) .literal_expr pos.val nodes (.alt 2 t) hit) (Q := fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧ ∃ v, t' = .val (.node v) ∧ Means nodes hit.value v) st toks src seeds pos _ x _ _
            (fun nodes t hit ⟨t', htt, v, htv, hmv⟩ => ⟨v, by rw [htt, htv]; exact a2 _ v, hmv⟩)
            (guard_pred_alt st toks src seeds pos x litStringsGuard litStringsAhead (.ref .strings)
              string.parse_strings _
              (fun s' hg' => lit_strings_guard_spec st toks src pos s' hg')
              (ref_alt st toks src seeds .strings _ pos x _ (by scalar_tac)
                (SeedsFit.lower hfit (by decide)) he hp hT)))
          (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 3 _
            (cx_mono st (specSrc src) (specToks toks) pos.val (.seq [.tok .KwNone]))
            (const_alt st toks src seeds .literal_expr 3 pos x .None .KwNone .None .None _ kw_none_kind
              (by simp [Spec.isLayoutKind]) rfl constant_none hr hp a3)
            (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 4 _
              (cx_mono st (specSrc src) (specToks toks) pos.val (.seq [.tok .KwTrue]))
              (const_alt st toks src seeds .literal_expr 4 pos x .True .KwTrue .True .True _ kw_true_kind
                (by simp [Spec.isLayoutKind]) rfl constant_true hr hp a4)
              (last_spec st toks src seeds pos x _ _ _ 5 _
                (const_alt st toks src seeds .literal_expr 5 pos x .False .KwFalse .False .False _ kw_false_kind
                  (by simp [Spec.isLayoutKind]) rfl constant_false hr hp a5)))))))
  rw [chain_run st _ _ .literal_expr pos.val
    [signedAlone, passAlt .complex_number, leAlt2, .seq [.tok .KwNone], .seq [.tok .KwTrue]]
    (.seq [.tok .KwFalse]) (literal_expr_not_leftRec st) (literal_expr_body st) n]
  rfl

theorem parse_literal_expr_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .signed_number pattern.parse_signed_number c)
    (hC : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .complex_number pattern.parse_complex_number c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .strings string.parse_strings c) :
    RuleSpec st toks src .literal_expr pattern.parse_literal_expr b := by
  rw [parse_literal_expr_eq]
  exact desc_rule_step st toks src .literal_expr literalExprBody b
    (fun c hc => literal_expr_raw_step st toks src hr c (hS c hc) (hC c hc) (hT c hc))

end seedbed_python.parser
