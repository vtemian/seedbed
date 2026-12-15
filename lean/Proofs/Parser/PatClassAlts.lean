import Proofs.Parser.PatClassClose
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem head_at (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (hf : f ≤ x.val / 2) (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (K : Hit tree.NodeId → Parser → Result AltOut)
    (hK : ∀ s1 (cls : Hit tree.NodeId) (i : Usize) (n' : Spec.Node), Good toks s1 → Grow s s1 →
      pos.val ≤ cls.«end».val → cls.«end».val + 1 < toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Means (viewOf s1) cls.value n' → i.val = cls.«end».val + 1 →
      K ⟨cls.value, i⟩ s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest
          (acc ++ [.val (.node n')] ++ [.tok cls.«end».val]) (cls.«end».val + 1)) f Q s1 r s' ⦄) :
    headS src s pos x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref .name_or_attr :: .tok .Lpar :: rest) acc pos.val)
      f Q s r s' ⦄ := by
  unfold headS
  refine callN_at NodeMv st toks src seeds pos f Q .name_or_attr pattern.parse_name_or_attr s pos x pos.val rfl
    hf (callee_rule st toks src .name_or_attr _ x hT seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms)
    _ _ _ ?_
  intro s1 hit v hg1 hgr hle hlt hm1 hms1 hmv
  obtain ⟨n', rfl, hmean⟩ := hmv
  refine tokS_at st toks src seeds pos f Q .Lpar disc_lpar (by simp) he s1 hg1 hm1 hms1 hit.«end»
    hit.«end».val rfl _ _ _ ?_
  intro hkL hlt2
  step as ⟨i, hi⟩
  exact hK s1 hit i n' hg1 hgr hle hlt2 hm1 hms1 hmean hi

def noKeywords : alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId :=
  (alloc.vec.Vec.new (Option tree.NodeId), alloc.vec.Vec.new tree.NodeId)

def classAlt1 : RuleFn := fun src s pos x =>
  headS src s pos x (fun cls s1 =>
    callV pattern.parse_positional_patterns src s1 cls.«end» x (fun pats s2 =>
      closeS s2 pos cls.value pats.«end» ⟨pats.value, noKeywords⟩))

theorem class_positional_eq : pattern.class_positional = classAlt1 := by
  funext src s pos x
  unfold classAlt1
  rw [← call_head_eq]
  unfold pattern.class_positional callN callV closeS optS tokS noKeywords pattern.empty_pairs
  simp only [bind_ok]
  rfl

def classPeg1 : Spec.Peg Spec.Rule :=
  .seq [.ref .name_or_attr, .tok .Lpar, .ref .positional_patterns, .opt (.tok .Comma), .tok .Rpar]

theorem class_positional_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x)
    (hL : ListSpec st toks src .positional_patterns pattern.parse_positional_patterns x) :
    AltSpec st toks src seeds pos classAlt1 x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n classPeg1) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .class_pattern pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold classAlt1
  refine head_at st toks src seeds pos x f _ hf hfit he hp hT s hg hml hm hms
    [.ref .positional_patterns, .opt (.tok .Comma), .tok .Rpar] [] _ ?_
  intro s1 cls i n' hg1 hgr hle hlt2 hm1 hms1 hmean hi
  have hml1 : s1.memo.val.length = toks.val.length := by rw [hgr.1]; exact hml
  refine callV_at ListMv st toks src seeds pos f _ .positional_patterns pattern.parse_positional_patterns
    s1 i x (cls.«end».val + 1) hi hf
    (callee_list st toks src .positional_patterns _ x hL seeds s1 i he
      (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg1 (by rw [hi]; exact hlt2) hml1 hm1 hms1) _ _ _ ?_
  intro s2 hit2 v2 hg2 hgr2 hle2 hlt3 hm2 hms2 hmv2
  obtain ⟨ps, rfl, hmps⟩ := hmv2
  refine close_alt st toks src seeds pos f _ s2 hg2 hr he hm2 hms2 hit2.«end» (by scalar_tac)
    cls.value ⟨hit2.value, noKeywords⟩ _ n' ps [] [] (hmean.grow hgr2.2) hmps (meansO_nil _)
    (MeansAll.nil _) (fun k hk => absurd hk (by simp)) ?_
  intro o e nodes id i' hi2 hmeans
  refine ⟨_, ?_, hmeans⟩
  rw [hi2]
  cases o <;> simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.classPatternAction, Spec.keywordNames]

def classAlt0 : RuleFn := fun src s pos x =>
  headS src s pos x (fun cls s1 =>
    tokS s1 cls.«end» token.TokenKind.Rpar (do
      let i ← cls.«end» + 1#usize
      let ca ← pattern.no_arguments
      pattern.class_node s1 pos i cls.value ca))

theorem class_without_arguments_eq : pattern.class_without_arguments = classAlt0 := by
  funext src s pos x
  unfold classAlt0
  rw [← call_head_eq]
  unfold pattern.class_without_arguments callN tokS
  rfl

def classAlt2 : RuleFn := fun src s pos x =>
  headS src s pos x (fun cls s1 =>
    callP pattern.parse_keyword_patterns src s1 cls.«end» x (fun kws s2 =>
      closeS s2 pos cls.value kws.«end» ⟨alloc.vec.Vec.new tree.NodeId, kws.value⟩))

theorem class_keywords_eq : pattern.class_keywords = classAlt2 := by
  funext src s pos x
  unfold classAlt2
  rw [← call_head_eq]
  unfold pattern.class_keywords callN callP closeS optS tokS
  rfl

def classAlt3 : RuleFn := fun src s pos x =>
  headS src s pos x (fun cls s1 =>
    callV pattern.parse_positional_patterns src s1 cls.«end» x (fun pats s2 =>
      tokS s2 pats.«end» token.TokenKind.Comma (do
        let i ← pats.«end» + 1#usize
        callP pattern.parse_keyword_patterns src s2 i x (fun kws s3 =>
          closeS s3 pos cls.value kws.«end» ⟨pats.value, kws.value⟩))))

theorem class_positional_keywords_eq : pattern.class_positional_keywords = classAlt3 := by
  funext src s pos x
  unfold classAlt3
  rw [← call_head_eq]
  unfold pattern.class_positional_keywords callN callV callP closeS optS tokS
  rfl

theorem no_arguments_eq : pattern.no_arguments ⦃ ca =>
    ca = ⟨alloc.vec.Vec.new tree.NodeId, noKeywords⟩ ⦄ := by
  unfold pattern.no_arguments pattern.empty_pairs noKeywords
  simp only [bind_ok, WP.spec_ok]

def classPeg0 : Spec.Peg Spec.Rule := .seq [.ref .name_or_attr, .tok .Lpar, .tok .Rpar]

theorem class_without_arguments_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x) :
    AltSpec st toks src seeds pos classAlt0 x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n classPeg0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .class_pattern pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold classAlt0
  refine head_at st toks src seeds pos x f _ hf hfit he hp hT s hg hml hm hms [.tok .Rpar] [] _ ?_
  intro s1 cls i n' hg1 hgr hle hlt2 hm1 hms1 hmean hi
  refine tokS_at st toks src seeds pos f _ .Rpar disc_rpar (by simp) he s1 hg1 hm1 hms1 i
    (cls.«end».val + 1) hi _ _ _ ?_
  intro hkR hlt3
  obtain ⟨hel, hkind⟩ := nonlayout_at toks i.val .Rpar hkR (by simp [Spec.isLayoutKind])
  simp only []
  step as ⟨i2, hi2⟩
  step with no_arguments_eq as ⟨ca, hca⟩
  subst hca
  refine final_post st toks src seeds pos f _ s1 s1 _ i _
    ([] ++ [.val (.node n')] ++ [.tok cls.«end».val] ++ [.tok i.val])
    (.matchClass n' [] (Spec.keywordNames []) [] (Spec.extra (specToks toks) pos.val (i.val + 1)))
    rfl (Grow.refl _) hm1 hms1 (by scalar_tac) hel hkind ?_ ?_
  · intro nodes id i' hi2' hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2']
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.classPatternAction, Spec.keywordNames]
  · refine WP.spec_mono (classnode_extra toks hr s1 pos i i2 hi2 cls.value _ hg1 (by scalar_tac) hel hkind
      n' [] [] [] hmean (MeansAll.nil _) (meansO_nil _) (MeansAll.nil _) (fun k hk => absurd hk (by simp))) ?_
    rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, a3, a4⟩

def classPeg2 : Spec.Peg Spec.Rule :=
  .seq [.ref .name_or_attr, .tok .Lpar, .ref .keyword_patterns, .opt (.tok .Comma), .tok .Rpar]

theorem class_keywords_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x)
    (hK : SpecG st toks src .keyword_patterns pattern.parse_keyword_patterns x) :
    AltSpec st toks src seeds pos classAlt2 x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n classPeg2) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .class_pattern pos.val nodes (.alt 2 t) hit) := by
  intro s hg hml hm hms
  unfold classAlt2
  refine head_at st toks src seeds pos x f _ hf hfit he hp hT s hg hml hm hms
    [.ref .keyword_patterns, .opt (.tok .Comma), .tok .Rpar] [] _ ?_
  intro s1 cls i n' hg1 hgr hle hlt2 hm1 hms1 hmean hi
  have hml1 : s1.memo.val.length = toks.val.length := by rw [hgr.1]; exact hml
  rw [show cls.«end».val + 1 = i.val from hi.symm]
  refine callP_spec Hitty.mean st toks src seeds pos f _ .keyword_patterns pattern.parse_keyword_patterns
    s1 i x hf
    (callee_g st toks src .keyword_patterns _ x hK seeds s1 i he
      (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg1 (by rw [hi]; exact hlt2) hml1 hm1 hms1) _ _ _ ?_
  intro s2 hit2 v2 hg2 hgr2 hle2 hlt3 hm2 hms2 hmv2 hsa
  obtain ⟨ks, vs, rfl, hmk, hmvs⟩ := hmv2
  refine close_alt st toks src seeds pos f _ s2 hg2 hr he hm2 hms2 hit2.«end» (by scalar_tac)
    cls.value ⟨alloc.vec.Vec.new tree.NodeId, hit2.value⟩ _ n' [] vs ks (hmean.grow hgr2.2)
    (MeansAll.nil _) hmk hmvs (kwps_keys st (specSrc src) (specToks toks) i.val hit2.«end».val ks vs hsa) ?_
  intro o e nodes id i' hi2 hmeans
  refine ⟨_, ?_, hmeans⟩
  rw [hi2]
  cases o <;> simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.classPatternAction]

def classPeg3 : Spec.Peg Spec.Rule :=
  .seq [.ref .name_or_attr, .tok .Lpar, .ref .positional_patterns, .tok .Comma, .ref .keyword_patterns,
    .opt (.tok .Comma), .tok .Rpar]

theorem class_positional_keywords_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x)
    (hL : ListSpec st toks src .positional_patterns pattern.parse_positional_patterns x)
    (hK : SpecG st toks src .keyword_patterns pattern.parse_keyword_patterns x) :
    AltSpec st toks src seeds pos classAlt3 x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n classPeg3) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .class_pattern pos.val nodes (.alt 3 t) hit) := by
  intro s hg hml hm hms
  unfold classAlt3
  refine head_at st toks src seeds pos x f _ hf hfit he hp hT s hg hml hm hms
    [.ref .positional_patterns, .tok .Comma, .ref .keyword_patterns, .opt (.tok .Comma), .tok .Rpar] [] _ ?_
  intro s1 cls i n' hg1 hgr hle hlt2 hm1 hms1 hmean hi
  have hml1 : s1.memo.val.length = toks.val.length := by rw [hgr.1]; exact hml
  refine callV_at ListMv st toks src seeds pos f _ .positional_patterns pattern.parse_positional_patterns
    s1 i x (cls.«end».val + 1) hi hf
    (callee_list st toks src .positional_patterns _ x hL seeds s1 i he
      (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg1 (by rw [hi]; exact hlt2) hml1 hm1 hms1) _ _ _ ?_
  intro s2 hit2 v2 hg2 hgr2 hle2 hlt3 hm2 hms2 hmv2
  obtain ⟨ps, rfl, hmps⟩ := hmv2
  have hml2 : s2.memo.val.length = toks.val.length := by rw [hgr2.1]; exact hml1
  refine tokS_at st toks src seeds pos f _ .Comma disc_comma (by simp) he s2 hg2 hm2 hms2 hit2.«end»
    hit2.«end».val rfl _ _ _ ?_
  intro hkc hlt4
  step as ⟨i3, hi3⟩
  rw [show hit2.«end».val + 1 = i3.val from hi3.symm]
  refine callP_spec Hitty.mean st toks src seeds pos f _ .keyword_patterns pattern.parse_keyword_patterns
    s2 i3 x hf
    (callee_g st toks src .keyword_patterns _ x hK seeds s2 i3 he
      (SeedsFit.later hfit (by rw [hi3]; scalar_tac)) hg2 (by rw [hi3]; exact hlt4) hml2 hm2 hms2) _ _ _ ?_
  intro s3 hit3 v3 hg3 hgr3 hle3 hlt5 hm3 hms3 hmv3 hsa
  obtain ⟨ks, vs, rfl, hmk, hmvs⟩ := hmv3
  refine close_alt st toks src seeds pos f _ s3 hg3 hr he hm3 hms3 hit3.«end» (by scalar_tac)
    cls.value ⟨hit2.value, hit3.value⟩ _ n' ps vs ks ((hmean.grow hgr2.2).grow hgr3.2)
    (hmps.grow hgr3.2) hmk hmvs
    (kwps_keys st (specSrc src) (specToks toks) i3.val hit3.«end».val ks vs hsa) ?_
  intro o e nodes id i' hi2 hmeans
  refine ⟨_, ?_, hmeans⟩
  rw [hi2]
  cases o <;> simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.classPatternAction]

end seedbed_python.parser
