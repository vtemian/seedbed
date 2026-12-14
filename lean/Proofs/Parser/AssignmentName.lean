import Proofs.Parser.AssignmentBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def annNameTail (src : Slice U8) (pos y : Usize) (annotation : Hit tree.NodeId) (state1 : Parser) :
    StepOut := do
  let (r1, state2) ← statement.annotation_value src state1 annotation.«end» y
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (value, «end») := val1
    let (r2, state3) ← action.store_name state2 pos
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      action.finish state3 (tree.NodeKind.Stmt
        (tree.Stmt.AnnAssign val2 annotation.value value 1#u32)) pos «end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, state3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

def annNameBody : RuleFn := fun src s pos y => do
  let b ← parser.«at» s pos token.TokenKind.Name
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» s i token.TokenKind.Colon
    if b1
    then
      let i1 ← pos + 2#usize
      refK expression.parse_expression src s i1 y (annNameTail src pos y)
    else
      let r ← no_match tree.NodeId
      ok (r, s)
  else
    let r ← no_match tree.NodeId
    ok (r, s)

theorem annotated_name_eq : statement.annotated_name = annNameBody := by
  funext src s pos y
  rw [statement.annotated_name]
  unfold annNameBody refK annNameTail
  rfl

theorem ann_name_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y pos : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y)
    (hpl : pos.val < toks.val.length)
    (s1 : Parser) (hit : Hit tree.NodeId) (av : Spec.Node) (hg : Good toks s1)
    (hml : s1.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) (hmv : Means (viewOf s1) hit.value av)
    (hlo : pos.val + 2 ≤ hit.«end».val) (hle : hit.«end».val ≤ toks.val.length)
    (hsol : SolidEnd toks hit.«end».val) :
    annNameTail src pos y hit s1 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kont st (specSrc src) (specToks toks) n [annOpt] [.tok pos.val, .tok (pos.val + 1)]
        (.ok (.val (.node av)) hit.«end».val)) f
      (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 0 t) hit')
      s1 r s' ⦄ := by
  unfold annNameTail
  step with annotation_value_spec st toks src seeds hr y hit.«end» f hf he hle
    (SeedsFit.later hfit (by scalar_tac)) hA ([.tok pos.val, .tok (pos.val + 1)] ++ [.val (.node av)]) s1 hg hml hm
    hms as ⟨r1, s2, b1, b2, b3⟩
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      subst_vars
      refine ⟨b1, b2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact b3
      | TooDeep o => exact b3
      | TooLarge => exact b3
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    obtain ⟨vo, e⟩ := val1
    simp only []
    obtain ⟨c1, c2, c3, c4, c5, o, k, hmo, hev⟩ := b3
    have hts : s2.tokens = toks := b1.1
    have hsolE : SolidEnd toks e.val := by
      rcases c3 with h | h
      · rw [h]; exact hsol
      · exact h
    step with store_name_exact toks s2 pos b1 hr (by rw [hts]; exact hpl) as ⟨r2, s3, k1, k2, k3, k4⟩
    have hm3 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s3) s3.memo.val := by
      rw [k3]; exact MemoCorrect.grow c4 k2.2
    have hms3 : MemoSolid toks s3.memo.val := by rw [k3]; exact c5
    step as ⟨cf2, hcf2⟩
    rcases k4 with ⟨rfl, hlen⟩ | ⟨tid, rfl, htid, hn2⟩
    · cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err e' =>
          simp only [unbranch, core.result.Result.Err.injEq] at hcf2
          subst hcf2
          step*
          subst_vars
          exact ⟨k1, b2.trans k2, trivial, trivial, trivial, hlen⟩
      | Continue val2 => simp [unbranch] at hcf2
    · cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err e' => simp [unbranch] at hcf2
      | Continue val2 =>
        simp only [unbranch, core.result.Result.Ok.injEq] at hcf2
        subst hcf2
        simp only []
        have hlt3 : pos.val < e.val := by scalar_tac
        step with finish_range toks s3 _ pos e k1 hr hlt3 c2 as ⟨r3, s4, f1, f2, f3, f4⟩
        have hm4 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s4) s4.memo.val := by
          rw [f3]; exact hm3.grow f2.2
        have hms4 : MemoSolid toks s4.memo.val := by rw [f3]; exact hms3
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel, hn3⟩
        · exact ⟨f1, b2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
        · obtain ⟨hs0, hs1, hs2⟩ := hsolE
          have hev' : Eventually (fun n => kont st (specSrc src) (specToks toks) n [annOpt]
              [.tok pos.val, .tok (pos.val + 1)] (.ok (.val (.node av)) hit.«end».val))
              (.ok (.seq [.tok pos.val, .tok (pos.val + 1), .val (.node av),
                .opt (o.map (fun c => .seq [.tok hit.«end».val, .val (.node c)]))]) e.val) := hev
          refine ⟨f1, b2.trans (k2.trans f2), ⟨by scalar_tac, c2, by rw [viewOf_nodes hn3]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨hm4, hms4⟩,
            .seq [.tok pos.val, .tok (pos.val + 1), .val (.node av),
              .opt (o.map (fun c => .seq [.tok hit.«end».val, .val (.node c)]))], hev', ?_⟩
          refine ⟨.annAssign (.name .Store (Spec.tokSpan (specToks toks) pos.val)) av o 1
            (Spec.extra (specToks toks) pos.val e.val), ?_, ?_⟩
          · exact assignment_act0 st _ _ _ _ _ _ _ _ _
          · rw [extra_range toks pos.val e.val hpl' hel hs0 hs2, tokSpan_spec toks pos.val hpl, hn3, hn2]
            have hrng : (s2.tokens.val[pos.val]'(by rw [hts]; exact hpl)).range =
                (toks.val[pos.val]).range := by simp only [hts]
            rw [hrng]
            obtain ⟨ka, hka⟩ := hmv.grow b2.2
            have hmo' : vo.mapM (meaning (viewOf s2) (max ka k)) = some o :=
              optionMapM_le (fun a => meaning_le_gen (View.Sub.refl _) k (max ka k) (Nat.le_max_right _ _) a)
                vo o hmo
            exact annassign_name_means (viewOf s2) _ tid hit.value vo _ _ av o (max ka k)
              (by rw [htid]; rfl) (by rw [hid, viewOf_nodes hn2]; simp; rfl)
              (meaning_le_gen (View.Sub.refl _) ka (max ka k) (Nat.le_max_left _ _) _ _ hka) hmo'

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)

theorem annAlt0_cx (h0 : Spec.kindAt toks p = some .Name) (h1 : Spec.kindAt toks (p + 1) = some .Colon) :
    cx st src toks p n annAlt0 = (Spec.run (Spec.grammar st) src toks n [] (p + 2) .expression).bind
      (kont st src toks n [annOpt] [.tok p, .tok (p + 1)]) := by
  simp only [cx_seq, SQ_tok, h0, h1, ↓reduceIte, SQ_ref]
  rfl

theorem annAlt0_no0 (h : Spec.kindAt toks p ≠ some .Name) : cx st src toks p n annAlt0 = some .fail := by
  simp [cx_seq, SQ_tok, h]

theorem annAlt0_no1 (h0 : Spec.kindAt toks p = some .Name) (h : Spec.kindAt toks (p + 1) ≠ some .Colon) :
    cx st src toks p n annAlt0 = some .fail := by
  simp [cx_seq, SQ_tok, h0, h]

end

theorem annotated_name_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val) (he : EndsEof toks)
    (hE : RuleSpec st toks src Spec.Rule.expression expression.parse_expression y)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y) :
    AltSpec st toks src seeds pos statement.annotated_name y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n annAlt0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 0 t) hit) := by
  rw [annotated_name_eq]
  intro s hg hml hm hms
  have ht := hg.1
  unfold annNameBody
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b0, hb0⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb0.mp hb
    have hk0 := kindAt_of_at toks s pos.val .Name ht hlt hkk
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with at_kind_spec s i .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hkk2⟩ := hb1.mp hb2
      have hk1 := kindAt_of_at toks s i.val .Colon ht hlt2 hkk2
      rw [hi'] at hk1
      have hn := next_lt_at he ht hlt2 hkk2 (by simp)
      rw [hi'] at hn
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = pos.val + 2 := hi1
      have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n annAlt0) = fun n =>
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i1.val .expression).bind
            (kont st (specSrc src) (specToks toks) n [annOpt] [.tok pos.val, .tok (pos.val + 1)]) := by
        funext n
        rw [annAlt0_cx st _ _ pos.val n hk0 hk1, hi1']
      rw [hF]
      refine refK_spec st toks src seeds .expression expression.parse_expression pos i1 y f hf he
        (by scalar_tac) (SeedsFit.later hfit (by scalar_tac)) hE
        (fun n => kont st (specSrc src) (specToks toks) n [annOpt] [.tok pos.val, .tok (pos.val + 1)])
        (fun _ => rfl) (fun _ => rfl)
        (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 0 t) hit')
        (annNameTail src pos y) s hg hml hm hms ?_
      intro s1 hit av _ hg1 hml1 hm1 hms1 hmv hho hsol
      exact ann_name_tail_spec st toks src seeds hr y pos f hf he hfit hA (by scalar_tac) s1 hit av hg1 hml1
        hm1 hms1 hmv (by have := hho.1; scalar_tac) hho.2.1 hsol
    · rename_i hb2
      have hk1 := kindAt_of_not_at toks s i.val .Colon ht (fun h => hb2 (hb1.mpr h))
      rw [hi'] at hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => annAlt0_no1 st _ _ pos.val n hk0 hk1)⟩
  · rename_i hb
    have hk0 := kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hb0.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => annAlt0_no0 st _ _ pos.val n hk0)⟩

end seedbed_python.parser
