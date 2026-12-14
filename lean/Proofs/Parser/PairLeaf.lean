import Proofs.Parser.PairBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def preAlt2 (k1 k2 : token.TokenKind) (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq [.tok k1, .tok k2, .ref N]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem preAlt2_yes (p n : Nat) (k1 k2 : token.TokenKind) (N : Spec.Rule) (h1 : Spec.kindAt toks p = some k1)
    (h2 : Spec.kindAt toks (p + 1) = some k2) :
    cx st src toks p n (preAlt2 k1 k2 N) =
      (Spec.run (Spec.grammar st) src toks n [] (p + 2) N).bind
        (tailRes (fun tr => .seq [.tok p, .tok (p + 1), tr])) := by
  simp [cx, preAlt2, Spec.exec, Spec.execSeq, Spec.seedFor, h1, h2, Spec.Peg.isCut]
  congr 1

theorem preAlt2_no1 (p n : Nat) (k1 k2 : token.TokenKind) (N : Spec.Rule) (h1 : Spec.kindAt toks p ≠ some k1) :
    cx st src toks p n (preAlt2 k1 k2 N) = some .fail := by
  simp [cx, preAlt2, Spec.exec, Spec.execSeq, Spec.seedFor, h1, Spec.Peg.isCut]

theorem preAlt2_no2 (p n : Nat) (k1 k2 : token.TokenKind) (N : Spec.Rule) (h1 : Spec.kindAt toks p = some k1)
    (h2 : Spec.kindAt toks (p + 1) ≠ some k2) :
    cx st src toks p n (preAlt2 k1 k2 N) = some .fail := by
  simp [cx, preAlt2, Spec.exec, Spec.execSeq, Spec.seedFor, h1, h2, Spec.Peg.isCut]

end

def cmpBody (which : expression.Compare) : PairFn := fun src s pos val => do
  let tk ← expression.compare_first_token which
  let b ← parser.«at» s pos tk
  if b
  then
    let o ← expression.compare_operand_start s pos which
    match o with
    | none =>
      let r1 ← no_match (tree.CmpOperator × tree.NodeId)
      ok (r1, s)
    | some start =>
      let (r1, s1) ← expression.parse_bitwise_or src s start val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none =>
          let r2 ← no_match (tree.CmpOperator × tree.NodeId)
          ok (r2, s1)
        | some operand =>
          let co ← expression.compare_operator which
          let r2 ← matched (co, operand.value) operand.«end»
          ok (r2, s1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit (tree.CmpOperator × tree.NodeId)))
            (core.convert.FromSame error.ParseError) residual
        ok (r2, s1)
  else
    let r1 ← no_match (tree.CmpOperator × tree.NodeId)
    ok (r1, s)

theorem compare_pair_eq (which : expression.Compare) (src : Slice U8) (s : Parser) (pos b : Usize) :
    expression.compare_pair src s pos b which = viaDescendP (cmpBody which) src s pos b := by
  unfold expression.compare_pair viaDescendP cmpBody
  rfl

def CmpKind (k : token.TokenKind) : Prop :=
  k = .EqEqual ∨ k = .NotEqual ∨ k = .LessEqual ∨ k = .Less ∨ k = .GreaterEqual ∨ k = .Greater ∨
    k = .KwNot ∨ k = .KwIn ∨ k = .KwIs

theorem CmpKind.ne_eof {k : token.TokenKind} (hk : CmpKind k) : k ≠ .EndOfFile := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem at_cmp_spec (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : CmpKind k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ :=
  at_kind_spec s pos k (fun k' => by
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases k' <;>
      simp [token.TokenKind.read_discriminant])

theorem cmp1_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (which : expression.Compare) (k1 : token.TokenKind) (op : tree.CmpOperator)
    (pos y : Usize) (f : Nat) (hk : CmpKind k1)
    (h1 : expression.compare_first_token which = ok k1)
    (h2 : expression.compare_second_token which = ok none)
    (ho : expression.compare_operator which = ok op)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt 0 (.seq [.tok pos.val, .val (.node v)])) = .cmp op v)
    (hfit : SeedsFit R seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or y) :
    AltSpecP st toks src seeds pos (cmpBody which) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k1 .bitwise_or)) f
      (fun nodes t hit => ActQP st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold cmpBody
  simp only [h1, bind_ok]
  step with at_cmp_spec s pos k1 hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k1 ht hlt hkk
    unfold expression.compare_operand_start
    simp only [h2, bind_ok]
    step as ⟨i1, hi1⟩
    step with hB seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
      (by rw [hi1]; exact next_lt_at he ht hlt hkk hk.ne_eof) hml hm hms as ⟨r1, s1, h1'⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1'
    rw [hi1] at g6
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k1 .bitwise_or)) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) .bitwise_or).bind
          (tailRes (fun tr => .seq [.tok pos.val, tr])) :=
      funext (fun n => preAlt_yes st _ _ pos.val n k1 .bitwise_or hk')
    have hA := agree_tail (k := fun tr => .seq [.tok pos.val, tr]) (Q' := fun _ _ => True)
      (agree_of_agrees (agrees_fuel_le st _ _ .bitwise_or _ _ hf _ g6) (Q := fun _ _ => True) (fun _ _ _ => trivial))
      (fun _ _ _ => trivial)
    rw [← hF] at hA
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases err <;> exact hA
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.CmpOperator × tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
      | some operand =>
        simp only [ho, bind_ok]
        step as ⟨r2, hr2⟩
        subst hr2
        obtain ⟨v, hsa, hmv⟩ := g6
        refine ⟨g1, g2, ⟨by have := g3.1; scalar_tac, g3.2.1, g3.2.2⟩, g4, ⟨g5, g7⟩, .seq [.tok pos.val, .val (.node v)], ?_, ⟨v, ?_, ?_⟩⟩
        · rw [hF]
          exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
        · exact hact operand.«end».val v
        · exact hmv
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.CmpOperator × tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt_no st _ _ _ n k1 .bitwise_or
      (kindAt_of_not_at toks s pos.val k1 ht (fun h => hb (hbb.mpr h))))⟩

theorem cmp2_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (which : expression.Compare) (k1 k2 : token.TokenKind) (op : tree.CmpOperator)
    (pos y : Usize) (f : Nat) (hk : CmpKind k1) (hk2 : CmpKind k2)
    (h1 : expression.compare_first_token which = ok k1)
    (h2 : expression.compare_second_token which = ok (some k2))
    (ho : expression.compare_operator which = ok op)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt 0 (.seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)])) = .cmp op v)
    (hfit : SeedsFit R seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or y) :
    AltSpecP st toks src seeds pos (cmpBody which) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt2 k1 k2 .bitwise_or)) f
      (fun nodes t hit => ActQP st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold cmpBody
  simp only [h1, bind_ok]
  step with at_cmp_spec s pos k1 hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k1 ht hlt hkk
    have hlt1 : pos.val + 1 < s.tokens.val.length := by
      have := next_lt_at he ht hlt hkk hk.ne_eof
      rw [ht]
      exact this
    unfold expression.compare_operand_start
    simp only [h2, bind_ok]
    step as ⟨i1, hi1⟩
    step with at_cmp_spec s i1 k2 hk2 as ⟨b2, hb2⟩
    by_cases hb' : b2 = true
    · obtain ⟨hlt2, hkk2⟩ := hb2.mp hb'
      have hk2' := kindAt_of_at toks s i1.val k2 ht hlt2 hkk2
      rw [hi1] at hk2'
      have hlt3 := next_lt_at he ht hlt2 hkk2 hk2.ne_eof
      simp only [hb', ite_true]
      step as ⟨i2, hi2⟩
      step with hB seeds s i2 he (SeedsFit.later hfit (by scalar_tac)) hg
        (by rw [hi2]; scalar_tac) hml hm hms as ⟨r1, s1, h1'⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1'
      rw [hi2] at g6
      have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt2 k1 k2 .bitwise_or)) =
          fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 2) .bitwise_or).bind
            (tailRes (fun tr => .seq [.tok pos.val, .tok (pos.val + 1), tr])) :=
        funext (fun n => preAlt2_yes st _ _ pos.val n k1 k2 .bitwise_or hk' hk2')
      have hA := agree_tail (k := fun tr => .seq [.tok pos.val, .tok (pos.val + 1), tr]) (Q' := fun _ _ => True)
        (agree_of_agrees (agrees_fuel_le st _ _ .bitwise_or _ _ hf _ g6) (Q := fun _ _ => True) (fun _ _ _ => trivial))
        (fun _ _ _ => trivial)
      rw [← hF] at hA
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err err =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
          cases err <;> exact hA
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only []
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.CmpOperator × tree.NodeId)))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
        | some operand =>
          simp only [ho, bind_ok]
          step as ⟨r2, hr2⟩
          subst hr2
          obtain ⟨v, hsa, hmv⟩ := g6
          refine ⟨g1, g2, ⟨by have := g3.1; scalar_tac, g3.2.1, g3.2.2⟩, g4, ⟨g5, g7⟩,
            .seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)], ?_, ⟨v, ?_, ?_⟩⟩
          · rw [hF]
            exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
          · exact hact operand.«end».val v
          · exact hmv
    · have hb2' : b2 = false := by simpa using hb'
      simp only [hb2', Bool.false_eq_true, ite_false, bind_ok]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.CmpOperator × tree.NodeId)))›
      refine ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt2_no2 st _ _ _ n k1 k2
        .bitwise_or hk' ?_)⟩
      have hn := kindAt_of_not_at toks s i1.val k2 ht (fun h => hb' (hb2.mpr h))
      rw [hi1] at hn
      exact hn
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.CmpOperator × tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt2_no1 st _ _ _ n k1 k2
      .bitwise_or (kindAt_of_not_at toks s pos.val k1 ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
