import Proofs.Parser.PairLeaf
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agree_of_agreesP {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {q f : Nat} {nodes : View}
    {Q : Spec.PTree Spec.Value → Hit (tree.CmpOperator × tree.NodeId) → Prop}
    {res : core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError}
    (h : AgreesP st src toks r q f nodes res)
    (hq : ∀ v hit, Means nodes hit.value.2 v → Q (.val (.cmp hit.value.1 v)) hit) :
    AgreeP (fun n => Spec.run (Spec.grammar st) src toks n [] q r) f Q (nodes.Big) res := by
  match res, h with
  | .Ok none, h => exact ev_run h
  | .Ok (some hit), ⟨v, h1, h2⟩ => exact ⟨_, ev_run h1, hq v hit h2⟩
  | .Err (.InvalidSyntax _), h => exact ev_run h
  | .Err (.TooDeep _), h => exact run_none_of_parseRule h
  | .Err .TooLarge, h => exact h

theorem pass_altP (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : PairFn) (pos y : Usize) (f : Nat)
    (hact : ∀ q op v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.cmp op v)])) = .cmp op v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : PairSpec st toks src N fN y) :
    AltSpecP st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) f
      (fun nodes t hit => ActQP st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agreeP_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ActQP st (specSrc src) (specToks toks) R pos.val (viewOf s1) (.alt i t) hit)
    (agree_of_agreesP (agreesP_fuel_le st _ _ N _ _ hf _ c6)
      (Q := fun t hit => ∃ v, t = .val (.cmp hit.value.1 v) ∧ Means (viewOf s1) hit.value.2 v)
      (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact hact _ hit.value.1 v, hmv⟩)
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n N)
  rw [← hF] at hA
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

theorem cmp1_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (R : Spec.Rule) (which : expression.Compare) (k1 : token.TokenKind) (op : tree.CmpOperator)
    (hk : CmpKind k1) (h1 : expression.compare_first_token which = ok k1)
    (h2 : expression.compare_second_token which = ok none)
    (ho : expression.compare_operator which = ok op)
    (hbody : (Spec.grammar st).body R = .choice ([] ++ [preAlt k1 .bitwise_or]))
    (hlr : (Spec.grammar st).leftRec R = false)
    (hact : ∀ (sr : List Nat) (tk : List Spec.Tok) p q v, (Spec.grammar st).action sr tk R p q
      (.alt 0 (.seq [.tok p, .val (.node v)])) = .cmp op v)
    (x : Usize) (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or x) :
    RawSpecP st toks src R (cmpBody which) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altP st toks src seeds R _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specP st toks src seeds pos x _ _ _ 0 _
      (cmp1_alt st toks src seeds R which k1 op pos x _ hk h1 h2 ho (fun q v => hact _ _ _ q v) hfit he hp
        (by scalar_tac) hB))
  rw [chain_run st _ _ R pos.val [] (preAlt k1 .bitwise_or) hlr hbody n]
  rfl

theorem cmp2_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (R : Spec.Rule) (which : expression.Compare) (k1 k2 : token.TokenKind) (op : tree.CmpOperator)
    (hk : CmpKind k1) (hk2 : CmpKind k2) (h1 : expression.compare_first_token which = ok k1)
    (h2 : expression.compare_second_token which = ok (some k2))
    (ho : expression.compare_operator which = ok op)
    (hbody : (Spec.grammar st).body R = .choice ([] ++ [preAlt2 k1 k2 .bitwise_or]))
    (hlr : (Spec.grammar st).leftRec R = false)
    (hact : ∀ (sr : List Nat) (tk : List Spec.Tok) p q v, (Spec.grammar st).action sr tk R p q
      (.alt 0 (.seq [.tok p, .tok (p + 1), .val (.node v)])) = .cmp op v)
    (x : Usize) (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or x) :
    RawSpecP st toks src R (cmpBody which) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altP st toks src seeds R _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specP st toks src seeds pos x _ _ _ 0 _
      (cmp2_alt st toks src seeds R which k1 k2 op pos x _ hk hk2 h1 h2 ho (fun q v => hact _ _ _ q v) hfit he hp
        (by scalar_tac) hB))
  rw [chain_run st _ _ R pos.val [] (preAlt2 k1 k2 .bitwise_or) hlr hbody n]
  rfl

theorem parse_eq_bitwise_or_eq : expression.parse_eq_bitwise_or = viaDescendP (cmpBody .Eq) := by
  funext src s pos b
  unfold expression.parse_eq_bitwise_or
  exact compare_pair_eq .Eq src s pos b

theorem eq_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .eq_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_eq_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .eq_bitwise_or expression.parse_eq_bitwise_or b := by
  rw [parse_eq_bitwise_or_eq]
  refine desc_pair_step st toks src .eq_bitwise_or (cmpBody .Eq) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .eq_bitwise_or .Eq .EqEqual .Eq (by simp [CmpKind]) rfl rfl rfl rfl
    (eq_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_noteq_bitwise_or_eq : expression.parse_noteq_bitwise_or = viaDescendP (cmpBody .NotEq) := by
  funext src s pos b
  unfold expression.parse_noteq_bitwise_or
  exact compare_pair_eq .NotEq src s pos b

theorem noteq_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .noteq_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_noteq_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .noteq_bitwise_or expression.parse_noteq_bitwise_or b := by
  rw [parse_noteq_bitwise_or_eq]
  refine desc_pair_step st toks src .noteq_bitwise_or (cmpBody .NotEq) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .noteq_bitwise_or .NotEq .NotEqual .NotEq (by simp [CmpKind]) rfl rfl rfl rfl
    (noteq_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_lte_bitwise_or_eq : expression.parse_lte_bitwise_or = viaDescendP (cmpBody .LtE) := by
  funext src s pos b
  unfold expression.parse_lte_bitwise_or
  exact compare_pair_eq .LtE src s pos b

theorem lte_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .lte_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_lte_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .lte_bitwise_or expression.parse_lte_bitwise_or b := by
  rw [parse_lte_bitwise_or_eq]
  refine desc_pair_step st toks src .lte_bitwise_or (cmpBody .LtE) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .lte_bitwise_or .LtE .LessEqual .LtE (by simp [CmpKind]) rfl rfl rfl rfl
    (lte_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_lt_bitwise_or_eq : expression.parse_lt_bitwise_or = viaDescendP (cmpBody .Lt) := by
  funext src s pos b
  unfold expression.parse_lt_bitwise_or
  exact compare_pair_eq .Lt src s pos b

theorem lt_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .lt_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_lt_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .lt_bitwise_or expression.parse_lt_bitwise_or b := by
  rw [parse_lt_bitwise_or_eq]
  refine desc_pair_step st toks src .lt_bitwise_or (cmpBody .Lt) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .lt_bitwise_or .Lt .Less .Lt (by simp [CmpKind]) rfl rfl rfl rfl
    (lt_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_gte_bitwise_or_eq : expression.parse_gte_bitwise_or = viaDescendP (cmpBody .GtE) := by
  funext src s pos b
  unfold expression.parse_gte_bitwise_or
  exact compare_pair_eq .GtE src s pos b

theorem gte_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .gte_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_gte_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .gte_bitwise_or expression.parse_gte_bitwise_or b := by
  rw [parse_gte_bitwise_or_eq]
  refine desc_pair_step st toks src .gte_bitwise_or (cmpBody .GtE) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .gte_bitwise_or .GtE .GreaterEqual .GtE (by simp [CmpKind]) rfl rfl rfl rfl
    (gte_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_gt_bitwise_or_eq : expression.parse_gt_bitwise_or = viaDescendP (cmpBody .Gt) := by
  funext src s pos b
  unfold expression.parse_gt_bitwise_or
  exact compare_pair_eq .Gt src s pos b

theorem gt_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .gt_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_gt_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .gt_bitwise_or expression.parse_gt_bitwise_or b := by
  rw [parse_gt_bitwise_or_eq]
  refine desc_pair_step st toks src .gt_bitwise_or (cmpBody .Gt) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .gt_bitwise_or .Gt .Greater .Gt (by simp [CmpKind]) rfl rfl rfl rfl
    (gt_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_notin_bitwise_or_eq : expression.parse_notin_bitwise_or = viaDescendP (cmpBody .NotIn) := by
  funext src s pos b
  unfold expression.parse_notin_bitwise_or
  exact compare_pair_eq .NotIn src s pos b

theorem notin_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .notin_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_notin_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .notin_bitwise_or expression.parse_notin_bitwise_or b := by
  rw [parse_notin_bitwise_or_eq]
  refine desc_pair_step st toks src .notin_bitwise_or (cmpBody .NotIn) b (fun c hc => ?_)
  exact cmp2_raw_step st toks src .notin_bitwise_or .NotIn .KwNot .KwIn .NotIn (by simp [CmpKind]) (by simp [CmpKind]) rfl rfl rfl rfl
    (notin_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_in_bitwise_or_eq : expression.parse_in_bitwise_or = viaDescendP (cmpBody .In) := by
  funext src s pos b
  unfold expression.parse_in_bitwise_or
  exact compare_pair_eq .In src s pos b

theorem in_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .in_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_in_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .in_bitwise_or expression.parse_in_bitwise_or b := by
  rw [parse_in_bitwise_or_eq]
  refine desc_pair_step st toks src .in_bitwise_or (cmpBody .In) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .in_bitwise_or .In .KwIn .In (by simp [CmpKind]) rfl rfl rfl rfl
    (in_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_isnot_bitwise_or_eq : expression.parse_isnot_bitwise_or = viaDescendP (cmpBody .IsNot) := by
  funext src s pos b
  unfold expression.parse_isnot_bitwise_or
  exact compare_pair_eq .IsNot src s pos b

theorem isnot_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .isnot_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_isnot_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .isnot_bitwise_or expression.parse_isnot_bitwise_or b := by
  rw [parse_isnot_bitwise_or_eq]
  refine desc_pair_step st toks src .isnot_bitwise_or (cmpBody .IsNot) b (fun c hc => ?_)
  exact cmp2_raw_step st toks src .isnot_bitwise_or .IsNot .KwIs .KwNot .IsNot (by simp [CmpKind]) (by simp [CmpKind]) rfl rfl rfl rfl
    (isnot_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

theorem parse_is_bitwise_or_eq : expression.parse_is_bitwise_or = viaDescendP (cmpBody .Is) := by
  funext src s pos b
  unfold expression.parse_is_bitwise_or
  exact compare_pair_eq .Is src s pos b

theorem is_bitwise_or_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .is_bitwise_or = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem parse_is_bitwise_or_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c) :
    PairSpec st toks src .is_bitwise_or expression.parse_is_bitwise_or b := by
  rw [parse_is_bitwise_or_eq]
  refine desc_pair_step st toks src .is_bitwise_or (cmpBody .Is) b (fun c hc => ?_)
  exact cmp1_raw_step st toks src .is_bitwise_or .Is .KwIs .Is (by simp [CmpKind]) rfl rfl rfl rfl
    (is_bitwise_or_not_leftRec st)
    (fun tk p q v => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comparePairAction])
    c (hB c hc)

end seedbed_python.parser
