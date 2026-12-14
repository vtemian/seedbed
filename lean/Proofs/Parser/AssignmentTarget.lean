import Proofs.Parser.AssignmentName
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def asgParenTail (inner : Hit tree.NodeId) (state1 : Parser) : StepOut := do
  let b1 ← parser.«at» state1 inner.«end» token.TokenKind.Rpar
  if b1
  then
    let i1 ← inner.«end» + 1#usize
    let r1 ← matched inner.value i1
    ok (r1, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state1)

def asgParenBody : RuleFn := fun src s pos y => do
  let b ← parser.«at» s pos token.TokenKind.Lpar
  if b
  then
    let i ← pos + 1#usize
    refK target.parse_single_target src s i y asgParenTail
  else
    let r ← no_match tree.NodeId
    ok (r, s)

theorem asg_paren_eq : statement.parenthesized_single_target = asgParenBody := by
  funext src s pos y
  rw [statement.parenthesized_single_target]
  unfold asgParenBody refK asgParenTail
  rfl

abbrev asgParenSeq : Spec.Peg Spec.Rule := .seq [.tok .Lpar, .ref .single_target, .tok .Rpar]

def AsgPQ (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ a b v, t = .seq [.tok a, .val (.node v), .tok b] ∧ Means nodes hit.value v

theorem asg_paren_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos : Usize) (f : Nat) (s1 : Parser) (hit : Hit tree.NodeId) (tv : Spec.Node)
    (hg : Good toks s1)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) (hmv : Means (viewOf s1) hit.value tv)
    (hlo : pos.val + 1 ≤ hit.«end».val)
    (hnode : hit.value.val < s1.arena.nodes.val.length) :
    asgParenTail hit s1 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val]
        (.ok (.val (.node tv)) hit.«end».val)) f AsgPQ s1 r s' ⦄ := by
  have ht := hg.1
  unfold asgParenTail
  step with at_kind_spec s1 hit.«end» .Rpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b1, hb1⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb1.mp hb
    have hk' := kindAt_of_at toks s1 hit.«end».val .Rpar ht hlt hkk
    have hlt' : hit.«end».val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = hit.«end».val + 1 := hi1
    step with matched_spec hit.value i1 as ⟨r1, hr1⟩
    subst hr1
    refine ⟨hg, Grow.refl _, ⟨by scalar_tac, by scalar_tac, hnode⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
      ⟨hm, hms⟩, .seq [.tok pos.val, .val (.node tv), .tok hit.«end».val], ?_, pos.val, hit.«end».val, tv,
      rfl, hmv⟩
    · have : i1.val - 1 = hit.«end».val := by scalar_tac
      have hkr := hk'
      rw [kindAt_specToks] at hkr
      simp [List.getElem?_eq_getElem hlt'] at hkr
      simp only [this, hkr]
      simp [Spec.isLayoutKind]
    · refine eventually_const (fun n => ?_)
      simp [kont, SQ_tok, hk', SQ_nil, hi1']
  · rename_i hb
    have hk' := kindAt_of_not_at toks s1 hit.«end».val .Rpar ht (fun h => hb (hb1.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [kont, SQ_tok, hk'])⟩

theorem asg_paren_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (he : EndsEof toks)
    (hS : RuleSpec st toks src Spec.Rule.single_target target.parse_single_target y) :
    AltSpec st toks src seeds pos statement.parenthesized_single_target y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n asgParenSeq) f AsgPQ := by
  rw [asg_paren_eq]
  intro s hg hml hm hms
  have ht := hg.1
  unfold asgParenBody
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b0, hb0⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb0.mp hb
    have hk0 := kindAt_of_at toks s pos.val .Lpar ht hlt hkk
    have hn := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n asgParenSeq) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i.val .single_target).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val]) := by
      funext n
      simp only [cx_seq, SQ_tok, hk0, ↓reduceIte, SQ_ref, hi']
      rfl
    rw [hF]
    refine refK_spec st toks src seeds .single_target target.parse_single_target pos i y f hf he
      (by scalar_tac) (SeedsFit.later hfit (by scalar_tac)) hS
      (fun n => kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val])
      (fun _ => rfl) (fun _ => rfl) AsgPQ asgParenTail s hg hml hm hms ?_
    intro s1 hit tv _ hg1 hml1 hm1 hms1 hmv hho hsol
    exact asg_paren_tail_spec st toks src seeds pos f s1 hit tv hg1 hm1 hms1 hmv
      (by have := hho.1; scalar_tac) hho.2.2
  · rename_i hb
    have hk0 := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb (hb0.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [cx_seq, SQ_tok, hk0])⟩

def annTgtFn : RuleFn :=
  orElse statement.parenthesized_single_target target.parse_single_subscript_attribute_target

def annTgtFin (src : Slice U8) (pos y : Usize) (target annotation : Hit tree.NodeId) (state3 : Parser) :
    StepOut := do
  let (r3, state4) ← statement.annotation_value src state3 annotation.«end» y
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    let (value, «end») := val3
    action.finish state4 (tree.NodeKind.Stmt
      (tree.Stmt.AnnAssign target.value annotation.value value 0#u32)) pos «end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state4)

def annTgtTail (src : Slice U8) (pos y : Usize) (target : Hit tree.NodeId) (state2 : Parser) :
    StepOut := do
  let b ← parser.«at» state2 target.«end» token.TokenKind.Colon
  if b
  then
    let i ← target.«end» + 1#usize
    refK expression.parse_expression src state2 i y (annTgtFin src pos y target)
  else
    let r ← no_match tree.NodeId
    ok (r, state2)

def annTgtBody : RuleFn := fun src s pos y => refK annTgtFn src s pos y (annTgtTail src pos y)

theorem annotated_target_eq : statement.annotated_target = annTgtBody := by
  funext src s pos y
  rw [statement.annotated_target]
  unfold annTgtBody refK annTgtFn orElse annTgtTail
  simp only [Std.bind_assoc]
  congr 1
  funext ⟨r, s1⟩
  cases r with
  | Ok v =>
    cases v with
    | none =>
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      rfl
    | some hit =>
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      rfl
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def AsgTQ (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, ((∃ a b, t = .alt 0 (.seq [.tok a, .val (.node v), .tok b])) ∨ t = .alt 1 (.val (.node v))) ∧
    Means nodes hit.value v

theorem cx_annTarget (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    cx st src toks p n annTarget =
      (cx st src toks p n asgParenSeq).bind (chooseNext 0
        ((cx st src toks p n (.ref .single_subscript_attribute_target)).bind (chooseNext 1 (some .fail)))) := by
  unfold cx annTarget
  simp only [Spec.exec]
  exact execChoice_chain (R := Spec.Rule) (V := Spec.Value) src toks _ []
    (Spec.Peg.ref Spec.Rule.single_subscript_attribute_target) p [asgParenSeq] 0

theorem anntgt_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hP : RuleSpec st toks src Spec.Rule.single_target target.parse_single_target y)
    (hS : RuleSpec st toks src Spec.Rule.single_subscript_attribute_target
      target.parse_single_subscript_attribute_target y) :
    AltSpec st toks src seeds pos annTgtFn y (fun n => cx st (specSrc src) (specToks toks) pos.val n annTarget)
      f AsgTQ := by
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n annTarget) = fun n =>
      (cx st (specSrc src) (specToks toks) pos.val n asgParenSeq).bind (chooseNext 0
        ((cx st (specSrc src) (specToks toks) pos.val n (.ref .single_subscript_attribute_target)).bind
          (chooseNext 1 (some .fail)))) :=
    funext (fun n => cx_annTarget st _ _ pos.val n)
  rw [hF]
  exact orElse_spec st toks src seeds pos y _ _ _ _ f 0 AsgTQ
    (cx_mono st (specSrc src) (specToks toks) pos.val asgParenSeq)
    (altSpec_mono_q st toks src seeds pos _ y _ f _ _
      (asg_paren_alt st toks src seeds pos y f hf hfit he hP)
      (fun nodes t hit ⟨a, b, v, ht, hm⟩ => ⟨v, Or.inl ⟨a, b, by rw [ht]⟩, hm⟩))
    (last_spec st toks src seeds pos y _ _ f 1 AsgTQ
      (altSpec_mono_q st toks src seeds pos _ y _ f _ _
        (ref_alt_node st toks src seeds .single_subscript_attribute_target _ pos y f hf he
          (SeedsFit.lower hfit (by decide)) hp hS)
        (fun nodes t hit ⟨v, ht, hm⟩ => ⟨v, Or.inr (by rw [ht]), hm⟩)))

end seedbed_python.parser
