import Proofs.Parser.PatStageC
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem disc_comma : ∀ k', k'.read_discriminant = token.TokenKind.Comma.read_discriminant ↔
    k' = token.TokenKind.Comma := fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]

theorem disc_rbrace : ∀ k', k'.read_discriminant = token.TokenKind.Rbrace.read_discriminant ↔
    k' = token.TokenKind.Rbrace := fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]

theorem disc_lbrace : ∀ k', k'.read_discriminant = token.TokenKind.Lbrace.read_discriminant ↔
    k' = token.TokenKind.Lbrace := fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]

def mapRestOnly : RuleFn := fun src s pos x => do
  let i ← pos + 1#usize
  callN pattern.parse_double_star_pattern src s i x (fun rest s1 =>
    optS s1 rest.«end» token.TokenKind.Comma (fun e =>
      tokS s1 e token.TokenKind.Rbrace (leafA s1 pos rest e)))

theorem map_rest_only_eq : pattern.mapping_rest_only = mapRestOnly := by
  funext src s pos x
  unfold pattern.mapping_rest_only mapRestOnly callN optS tokS leafA
  rfl

def mapAlt1 : Spec.Peg Spec.Rule :=
  .seq [.tok .Lbrace, .ref .double_star_pattern, .opt (.tok .Comma), .tok .Rbrace]

theorem map_rest_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .mapping_pattern seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hn1 : pos.val + 1 < toks.val.length)
    (hk0 : Spec.kindAt (specToks toks) pos.val = some .Lbrace)
    (hT : RuleSpec st toks src .double_star_pattern pattern.parse_double_star_pattern x) :
    AltSpec st toks src seeds pos mapRestOnly x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n mapAlt1) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold mapRestOnly
  step as ⟨i, hi⟩
  have hi' : i.val = pos.val + 1 := hi
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n mapAlt1) = fun n =>
      SQ st (specSrc src) (specToks toks) n [.ref .double_star_pattern, .opt (.tok .Comma), .tok .Rbrace]
        [.tok pos.val] (pos.val + 1) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_tok]
    simp only [hk0, ↓reduceIte, List.nil_append]
  rw [hF]
  refine callN_at NodeMv st toks src seeds pos f _ .double_star_pattern pattern.parse_double_star_pattern s i x
    (pos.val + 1) hi' hf (callee_rule st toks src .double_star_pattern _ x hT seeds s i he
      (SeedsFit.later hfit (by rw [hi']; scalar_tac)) hg (by rw [hi']; exact hn1) hml hm hms) _ _ _ ?_
  intro s1 hit v hg1 hgr hle hlt hm1 hms1 hmv
  obtain ⟨n', rfl, hmean⟩ := hmv
  refine optS_at st toks src seeds pos f _ .Comma disc_comma s1 hg1 hit.«end» hit.«end».val rfl _ _ _ ?_ ?_
  · intro e he' hkc
    refine tokS_at st toks src seeds pos f _ .Rbrace disc_rbrace (by simp) he s1 hg1 hm1 hms1 e _ he'
      _ _ _ ?_
    intro hkR hlt2
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rbrace hkR (by simp [Spec.isLayoutKind])
    have hleaf := leafA_spec toks hr s1 hg1 pos hit e (by scalar_tac) hlt (by scalar_tac) hel hkind
    refine final_post st toks src seeds pos f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 1 t) hit) s1 s1 (leafA s1 pos hit e) e _ ([.tok pos.val] ++ [.val (.node n')] ++ [.opt (some (.tok hit.«end».val))] ++ [.tok e.val]) _ rfl (Grow.refl _) hm1 hms1 ?_ hel hkind ?_ hleaf
    · scalar_tac
    intro nodes id i' hi2 hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2]
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.mappingPatternAction,
      Spec.restIndex]
  · intro e he' hkc
    refine tokS_at st toks src seeds pos f _ .Rbrace disc_rbrace (by simp) he s1 hg1 hm1 hms1 e _ he'
      _ _ _ ?_
    intro hkR hlt2
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rbrace hkR (by simp [Spec.isLayoutKind])
    have hleaf := leafA_spec toks hr s1 hg1 pos hit e (by scalar_tac) hlt (by scalar_tac) hel hkind
    refine final_post st toks src seeds pos f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 1 t) hit) s1 s1 (leafA s1 pos hit e) e _ ([.tok pos.val] ++ [.val (.node n')] ++ [.opt none] ++ [.tok e.val]) _ rfl (Grow.refl _) hm1 hms1 ?_ hel hkind ?_ hleaf
    · scalar_tac
    intro nodes id i' hi2 hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2]
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.mappingPatternAction,
      Spec.restIndex, he']


def mapItemsRest : RuleFn := fun src s pos x => do
  let i ← pos + 1#usize
  callP pattern.parse_items_pattern src s i x (fun items s1 =>
    tokS s1 items.«end» token.TokenKind.Comma (do
      let i1 ← items.«end» + 1#usize
      callN pattern.parse_double_star_pattern src s1 i1 x (fun rest s2 =>
        optS s2 rest.«end» token.TokenKind.Comma (fun e =>
          tokS s2 e token.TokenKind.Rbrace (leafB s2 pos items rest e)))))

theorem map_items_rest_eq : pattern.mapping_items_rest = mapItemsRest := by
  funext src s pos x
  unfold pattern.mapping_items_rest mapItemsRest callP callN optS tokS leafB
  rfl

def mapItemsOnly : RuleFn := fun src s pos x => do
  let i ← pos + 1#usize
  callP pattern.parse_items_pattern src s i x (fun items s1 =>
    optS s1 items.«end» token.TokenKind.Comma (fun e =>
      tokS s1 e token.TokenKind.Rbrace (leafC s1 pos items e)))

theorem map_items_only_eq : pattern.mapping_items_only = mapItemsOnly := by
  funext src s pos x
  unfold pattern.mapping_items_only mapItemsOnly callP optS tokS leafC
  rfl

def mapAlt2 : Spec.Peg Spec.Rule :=
  .seq [.tok .Lbrace, .ref .items_pattern, .tok .Comma, .ref .double_star_pattern, .opt (.tok .Comma),
    .tok .Rbrace]

def mapAlt3 : Spec.Peg Spec.Rule :=
  .seq [.tok .Lbrace, .ref .items_pattern, .opt (.tok .Comma), .tok .Rbrace]

theorem map_items_rest_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .mapping_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hn1 : pos.val + 1 < toks.val.length)
    (hk0 : Spec.kindAt (specToks toks) pos.val = some .Lbrace)
    (hI : SpecG st toks src .items_pattern pattern.parse_items_pattern x)
    (hT : RuleSpec st toks src .double_star_pattern pattern.parse_double_star_pattern x) :
    AltSpec st toks src seeds pos mapItemsRest x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n mapAlt2) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 2 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold mapItemsRest
  step as ⟨i, hi⟩
  have hi' : i.val = pos.val + 1 := hi
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n mapAlt2) = fun n =>
      SQ st (specSrc src) (specToks toks) n [.ref .items_pattern, .tok .Comma, .ref .double_star_pattern,
        .opt (.tok .Comma), .tok .Rbrace] [.tok pos.val] (pos.val + 1) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_tok]
    simp only [hk0, ↓reduceIte, List.nil_append]
  rw [hF]
  refine callP_at Hitty.mean st toks src seeds pos f _ .items_pattern pattern.parse_items_pattern s i x
    (pos.val + 1) hi' hf (callee_g st toks src .items_pattern _ x hI seeds s i he
      (SeedsFit.later hfit (by rw [hi']; scalar_tac)) hg (by rw [hi']; exact hn1) hml hm hms) _ _ _ ?_
  intro s1 hit v hg1 hgr hle hlt hm1 hms1 hmv
  obtain ⟨ks, vs, rfl, hmk, hmvs⟩ := hmv
  refine tokS_at st toks src seeds pos f _ .Comma disc_comma (by simp) he s1 hg1 hm1 hms1 hit.«end»
    hit.«end».val rfl _ _ _ ?_
  intro hkc hlt2
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = hit.«end».val + 1 := hi1
  have hml1 : s1.memo.val.length = toks.val.length := by rw [hgr.1]; exact hml
  refine callN_at NodeMv st toks src seeds pos f _ .double_star_pattern pattern.parse_double_star_pattern
    s1 i1 x (hit.«end».val + 1) hi1' hf (callee_rule st toks src .double_star_pattern _ x hT seeds s1 i1 he
      (SeedsFit.later hfit (by rw [hi1']; scalar_tac)) hg1 (by rw [hi1']; exact hlt2) hml1 hm1 hms1) _ _ _ ?_
  intro s2 hit2 v2 hg2 hgr2 hle2 hlt3 hm2 hms2 hmv2
  obtain ⟨n', rfl, hmean⟩ := hmv2
  have hgr' : Grow s s2 := hgr.trans hgr2
  refine optS_at st toks src seeds pos f _ .Comma disc_comma s2 hg2 hit2.«end» hit2.«end».val rfl _ _ _ ?_ ?_
  · intro e he' hkc2
    refine tokS_at st toks src seeds pos f _ .Rbrace disc_rbrace (by simp) he s2 hg2 hm2 hms2 e _ he'
      _ _ _ ?_
    intro hkR hlt4
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rbrace hkR (by simp [Spec.isLayoutKind])
    have hleaf := leafB_spec toks hr s2 hg2 pos hit hit2 e (by scalar_tac) hlt3 (by scalar_tac) hel hkind ks vs
        (hmk.grow hgr2.2) (hmvs.grow hgr2.2)
    refine final_post st toks src seeds pos f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 2 t) hit) s2 s2 (leafB s2 pos hit hit2 e) e _ ([.tok pos.val] ++ [.val (.pairs ks vs)] ++ [.tok hit.«end».val] ++ [.val (.node n')] ++ [.opt (some (.tok hit2.«end».val))] ++ [.tok e.val]) _ rfl (Grow.refl _) hm2 hms2 ?_ hel hkind ?_ hleaf
    · scalar_tac
    intro nodes id i' hi2 hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2]
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.mappingPatternAction,
      Spec.restIndex]
  · intro e he' hkc2
    refine tokS_at st toks src seeds pos f _ .Rbrace disc_rbrace (by simp) he s2 hg2 hm2 hms2 e _ he'
      _ _ _ ?_
    intro hkR hlt4
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rbrace hkR (by simp [Spec.isLayoutKind])
    have hleaf := leafB_spec toks hr s2 hg2 pos hit hit2 e (by scalar_tac) hlt3 (by scalar_tac) hel hkind ks vs
        (hmk.grow hgr2.2) (hmvs.grow hgr2.2)
    refine final_post st toks src seeds pos f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 2 t) hit) s2 s2 (leafB s2 pos hit hit2 e) e _ ([.tok pos.val] ++ [.val (.pairs ks vs)] ++ [.tok hit.«end».val] ++ [.val (.node n')] ++ [.opt none] ++ [.tok e.val]) _ rfl (Grow.refl _) hm2 hms2 ?_ hel hkind ?_ hleaf
    · scalar_tac
    intro nodes id i' hi2 hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2]
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.mappingPatternAction,
      Spec.restIndex, he']

theorem map_items_only_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .mapping_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hn1 : pos.val + 1 < toks.val.length)
    (hk0 : Spec.kindAt (specToks toks) pos.val = some .Lbrace)
    (hI : SpecG st toks src .items_pattern pattern.parse_items_pattern x) :
    AltSpec st toks src seeds pos mapItemsOnly x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n mapAlt3) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 3 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold mapItemsOnly
  step as ⟨i, hi⟩
  have hi' : i.val = pos.val + 1 := hi
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n mapAlt3) = fun n =>
      SQ st (specSrc src) (specToks toks) n [.ref .items_pattern, .opt (.tok .Comma), .tok .Rbrace]
        [.tok pos.val] (pos.val + 1) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_tok]
    simp only [hk0, ↓reduceIte, List.nil_append]
  rw [hF]
  refine callP_at Hitty.mean st toks src seeds pos f _ .items_pattern pattern.parse_items_pattern s i x
    (pos.val + 1) hi' hf (callee_g st toks src .items_pattern _ x hI seeds s i he
      (SeedsFit.later hfit (by rw [hi']; scalar_tac)) hg (by rw [hi']; exact hn1) hml hm hms) _ _ _ ?_
  intro s1 hit v hg1 hgr hle hlt hm1 hms1 hmv
  obtain ⟨ks, vs, rfl, hmk, hmvs⟩ := hmv
  refine optS_at st toks src seeds pos f _ .Comma disc_comma s1 hg1 hit.«end» hit.«end».val rfl _ _ _ ?_ ?_
  · intro e he' hkc
    refine tokS_at st toks src seeds pos f _ .Rbrace disc_rbrace (by simp) he s1 hg1 hm1 hms1 e _ he'
      _ _ _ ?_
    intro hkR hlt2
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rbrace hkR (by simp [Spec.isLayoutKind])
    have hleaf := leafC_spec toks hr s1 hg1 pos hit e (by scalar_tac) hel hkind ks vs hmk hmvs
    refine final_post st toks src seeds pos f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 3 t) hit) s1 s1 (leafC s1 pos hit e) e _ ([.tok pos.val] ++ [.val (.pairs ks vs)] ++ [.opt (some (.tok hit.«end».val))] ++ [.tok e.val]) _ rfl (Grow.refl _) hm1 hms1 ?_ hel hkind ?_ hleaf
    · scalar_tac
    intro nodes id i' hi2 hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2]
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.mappingPatternAction]
  · intro e he' hkc
    refine tokS_at st toks src seeds pos f _ .Rbrace disc_rbrace (by simp) he s1 hg1 hm1 hms1 e _ he'
      _ _ _ ?_
    intro hkR hlt2
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rbrace hkR (by simp [Spec.isLayoutKind])
    have hleaf := leafC_spec toks hr s1 hg1 pos hit e (by scalar_tac) hel hkind ks vs hmk hmvs
    refine final_post st toks src seeds pos f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val nodes (.alt 3 t) hit) s1 s1 (leafC s1 pos hit e) e _ ([.tok pos.val] ++ [.val (.pairs ks vs)] ++ [.opt none] ++ [.tok e.val]) _ rfl (Grow.refl _) hm1 hms1 ?_ hel hkind ?_ hleaf
    · scalar_tac
    intro nodes id i' hi2 hmeans
    refine ⟨_, ?_, hmeans⟩
    rw [hi2]
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.mappingPatternAction]

end seedbed_python.parser
