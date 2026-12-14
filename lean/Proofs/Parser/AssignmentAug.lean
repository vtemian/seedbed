import Proofs.Parser.AssignmentOp
import Proofs.Parser.CmpLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def augFinish (pos : Usize) (target : Hit tree.NodeId) (op : Hit tree.Operator) (value : Hit tree.NodeId)
    (s3 : Parser) : StepOut :=
  action.finish s3 (tree.NodeKind.Stmt (tree.Stmt.AugAssign target.value op.value value.value)) pos
    value.«end»

def augTail1 (src : Slice U8) (pos y : Usize) (target : Hit tree.NodeId) (op : Hit tree.Operator)
    (s2 : Parser) : StepOut :=
  refK statement.parse_annotated_rhs src s2 op.«end» y (augFinish pos target op)

def augTail0 (src : Slice U8) (pos y : Usize) (target : Hit tree.NodeId) (s1 : Parser) : StepOut :=
  refKop statement.parse_augassign src s1 target.«end» y (augTail1 src pos y target)

def augBody : RuleFn := fun src s pos y => refK target.parse_single_target src s pos y (augTail0 src pos y)

theorem augmented_assignment_eq : statement.augmented_assignment = augBody := by
  funext src s pos y
  rw [statement.augmented_assignment]
  unfold augBody augTail0 augTail1 augFinish refK refKop
  rfl

abbrev augItems : List (Spec.Peg Spec.Rule) := [.ref .single_target, .ref .augassign, .cut, .ref .annotated_rhs]

theorem aug_fin_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos : Usize) (f : Nat) (_hpl : pos.val < toks.val.length)
    (target : Hit tree.NodeId) (op : Hit tree.Operator) (value : Hit tree.NodeId) (tv vv : Spec.Node)
    (s3 : Parser) (hg : Good toks s3)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s3) s3.memo.val)
    (hms : MemoSolid toks s3.memo.val) (hmt : Means (viewOf s3) target.value tv)
    (hmv : Means (viewOf s3) value.value vv) (hlo : pos.val < value.«end».val)
    (hle : value.«end».val ≤ toks.val.length) (hsol : SolidEnd toks value.«end».val) :
    augFinish pos target op value s3 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kxC st (specSrc src) (specToks toks) 3 n [] [.val (.node tv), .val (.op op.value), .empty]
        (.ok (.val (.node vv)) value.«end».val)) f
      (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit') s3 r s' ⦄ := by
  unfold augFinish
  step with finish_range toks s3 _ pos value.«end» hg hr hlo hle as ⟨r3, s4, f1, f2, f3, f4⟩
  have hm4 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s4) s4.memo.val := by
    rw [f3]; exact hm.grow f2.2
  have hms4 : MemoSolid toks s4.memo.val := by rw [f3]; exact hms
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel, hn3⟩
  · exact ⟨f1, f2, trivial, trivial, trivial, hlen⟩
  · obtain ⟨hs0, hs1, hs2⟩ := hsol
    refine ⟨f1, f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn3]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
      ⟨hm4, hms4⟩, .alt 3 (.seq [.val (.node tv), .val (.op op.value), .empty, .val (.node vv)]),
      eventually_const (fun n => rfl), ?_⟩
    refine ⟨.augAssign tv op.value vv (Spec.extra (specToks toks) pos.val value.«end».val), ?_, ?_⟩
    · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.assignmentAction]
    · rw [extra_range toks pos.val value.«end».val hpl' hel hs0 hs2, hn3]
      obtain ⟨kt, hkt⟩ := hmt
      obtain ⟨kv, hkv⟩ := hmv
      exact augassign_means (viewOf s3) _ target.value value.value op.value _ tv vv (max kt kv)
        (by rw [hid]; rfl)
        (meaning_le_gen (View.Sub.refl _) kt _ (Nat.le_max_left _ _) _ _ hkt)
        (meaning_le_gen (View.Sub.refl _) kv _ (Nat.le_max_right _ _) _ _ hkv)

theorem aug_tail1_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (y pos : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y)
    (hpl : pos.val < toks.val.length) (target : Hit tree.NodeId) (op : Hit tree.Operator) (tv : Spec.Node)
    (s2 : Parser) (hg : Good toks s2) (hml : s2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val) (hmt : Means (viewOf s2) target.value tv)
    (hlo : pos.val < op.«end».val) (_hle : op.«end».val ≤ toks.val.length)
    (hsol : SolidEnd toks op.«end».val) :
    augTail1 src pos y target op s2 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kx st (specSrc src) (specToks toks) 3 n [.cut, .ref .annotated_rhs] [.val (.node tv)]
        (.ok (.val (.op op.value)) op.«end».val)) f
      (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit') s2 r s' ⦄ := by
  unfold augTail1
  have hF : (fun n => kx st (specSrc src) (specToks toks) 3 n [.cut, .ref .annotated_rhs] [.val (.node tv)]
      (.ok (.val (.op op.value)) op.«end».val)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] op.«end».val .annotated_rhs).bind
        (kxC st (specSrc src) (specToks toks) 3 n [] [.val (.node tv), .val (.op op.value), .empty]) := by
    funext n
    simp only [kx, SQx_cut, SQCx_ref]
    rfl
  rw [hF]
  refine refK_spec st toks src seeds .annotated_rhs statement.parse_annotated_rhs pos op.«end» y f hf he
    (solidEnd_lt he hsol) (SeedsFit.later hfit hlo) hA
    (fun n => kxC st (specSrc src) (specToks toks) 3 n [] [.val (.node tv), .val (.op op.value), .empty])
    (fun _ => rfl) (fun _ => rfl)
    (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit')
    (augFinish pos target op) s2 hg hml hm hms ?_
  intro s3 value vv hgr hg3 hml3 hm3 hms3 hmv hho hsolv
  exact aug_fin_spec st toks src seeds hr pos f hpl target op value tv vv s3 hg3 hm3 hms3 (hmt.grow hgr.2) hmv
    (by have := hho.1; scalar_tac) hho.2.1 hsolv

theorem aug_tail0_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (y pos : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (hO : AugassignSpec st toks src y)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y)
    (hpl : pos.val < toks.val.length) (s1 : Parser) (target : Hit tree.NodeId) (tv : Spec.Node)
    (hg : Good toks s1) (hml : s1.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) (hmt : Means (viewOf s1) target.value tv)
    (hlo : pos.val ≤ target.«end».val) (hsol : SolidEnd toks target.«end».val) :
    augTail0 src pos y target s1 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kx st (specSrc src) (specToks toks) 3 n [.ref .augassign, .cut, .ref .annotated_rhs] []
        (.ok (.val (.node tv)) target.«end».val)) f
      (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit') s1 r s' ⦄ := by
  unfold augTail0
  have hF : (fun n => kx st (specSrc src) (specToks toks) 3 n [.ref .augassign, .cut, .ref .annotated_rhs] []
      (.ok (.val (.node tv)) target.«end».val)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] target.«end».val .augassign).bind
        (kx st (specSrc src) (specToks toks) 3 n [.cut, .ref .annotated_rhs] [.val (.node tv)]) := by
    funext n
    simp only [kx, SQx_ref]
    rfl
  rw [hF]
  have hlt := solidEnd_lt he hsol
  refine refKop_spec st toks src seeds statement.parse_augassign pos target.«end» y f hf he hlt
    (SeedsFit.lower (rule' := .augassign) (by
      rcases Nat.eq_or_lt_of_le hlo with h | h
      · rw [← h]; exact hfit
      · exact SeedsFit.later hfit h) (by decide)) hO
    (fun n => kx st (specSrc src) (specToks toks) 3 n [.cut, .ref .annotated_rhs] [.val (.node tv)])
    (fun _ => rfl) (fun _ => rfl)
    (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit')
    (augTail1 src pos y target) s1 hg hml hm hms ?_
  intro s2 op hgr hg2 hml2 hm2 hms2 hlt2 hle2 hsol2
  exact aug_tail1_spec st toks src seeds hr y pos f hf he hfit hA hpl target op tv s2 hg2 hml2 hm2 hms2
    (hmt.grow hgr.2) (by scalar_tac) hle2 hsol2

theorem augmented_assignment_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val) (he : EndsEof toks)
    (hpl : pos.val < toks.val.length)
    (hP : RuleSpec st toks src Spec.Rule.single_target target.parse_single_target y)
    (hO : AugassignSpec st toks src y)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y) :
    AltSpec st toks src seeds pos statement.augmented_assignment y
      (fun n => SQx st (specSrc src) (specToks toks) 3 n augItems [] pos.val) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit) := by
  rw [augmented_assignment_eq]
  intro s hg hml hm hms
  have hF : (fun n => SQx st (specSrc src) (specToks toks) 3 n augItems [] pos.val) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .single_target).bind
        (kx st (specSrc src) (specToks toks) 3 n [.ref .augassign, .cut, .ref .annotated_rhs] []) :=
    funext (fun n => SQx_ref st _ _ 3 n .single_target _ [] pos.val)
  rw [hF]
  unfold augBody
  refine refK_spec st toks src seeds .single_target target.parse_single_target pos pos y f hf he hpl
    (SeedsFit.lower hfit (by decide)) hP
    (fun n => kx st (specSrc src) (specToks toks) 3 n [.ref .augassign, .cut, .ref .annotated_rhs] [])
    (fun _ => rfl) (fun _ => rfl)
    (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes t hit)
    (augTail0 src pos y) s hg hml hm hms ?_
  intro s1 target tv _ hg1 hml1 hm1 hms1 hmv hho hsol
  exact aug_tail0_spec st toks src seeds hr y pos f hf he hfit hO hA hpl s1 target tv hg1 hml1 hm1 hms1 hmv
    hho.1 hsol

end seedbed_python.parser
