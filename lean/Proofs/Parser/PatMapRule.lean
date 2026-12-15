import Proofs.Parser.PatMapAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def mapAlt0 : Spec.Peg Spec.Rule := .seq [.tok .Lbrace, .tok .Rbrace]

def mapTail : RuleFn := orElse mapRestOnly (orElse mapItemsRest mapItemsOnly)

def mapRaw : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos token.TokenKind.Lbrace
  if b
  then do
    let i ← pos + 1#usize
    let b1 ← parser.«at» s i token.TokenKind.Rbrace
    if b1
    then do
      let i1 ← pos + 2#usize
      let p ← pattern.empty_pairs
      pattern.mapping_node s pos i1 p none
    else mapTail src s pos x
  else do
    let r ← no_match tree.NodeId
    ok (r, s)

theorem parse_mapping_pattern_eq : pattern.parse_mapping_pattern = viaDescend mapRaw := by
  funext src s pos x
  unfold pattern.parse_mapping_pattern viaDescend mapRaw mapTail orElse
  simp only [map_rest_only_eq, map_items_rest_eq, map_items_only_eq]
  rfl

def mapChain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    Option (Spec.Res Spec.Value) :=
  (cx st src toks pos n mapAlt0).bind (chooseNext 0 ((cx st src toks pos n mapAlt1).bind
    (chooseNext 1 ((cx st src toks pos n mapAlt2).bind
      (chooseNext 2 ((cx st src toks pos n mapAlt3).bind (chooseNext 3 (some .fail))))))))

theorem mapping_body (st : Spec.Stubs) : (Spec.grammar st).body .mapping_pattern =
    .choice ([mapAlt0, mapAlt1, mapAlt2] ++ [mapAlt3]) := rfl

theorem mapping_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .mapping_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem map_alt_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .mapping_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hI : SpecG st toks src .items_pattern pattern.parse_items_pattern x)
    (hT : RuleSpec st toks src .double_star_pattern pattern.parse_double_star_pattern x) :
    AltSpec st toks src seeds pos mapRaw x (mapChain st (specSrc src) (specToks toks) pos.val) f
      (ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold mapRaw
  step with at_kind_spec s pos .Lbrace disc_lbrace as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk0 := kindAt_of_at toks s pos.val .Lbrace ht hlt hkk
    have hn1 := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with at_kind_spec s i .Rbrace disc_rbrace as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
      have hk1 := kindAt_of_at toks s i.val .Rbrace ht hlt2 hkk2
      rw [hi'] at hk1
      step as ⟨i1, hi1⟩
      step with empty_pairs_eq as ⟨p, hp⟩
      subst hp
      obtain ⟨hel, hkind⟩ := nonlayout_at toks i.val .Rbrace (by rw [hi']; exact hk1)
        (by simp [Spec.isLayoutKind])
      refine final_postT st toks src seeds pos f (ActQ st (specSrc src) (specToks toks) .mapping_pattern pos.val)
        s s _ i _ (.alt 0 (.seq [.tok pos.val, .tok (pos.val + 1)]))
        (.matchMapping [] [] none (Spec.extra (specToks toks) pos.val (i.val + 1))) ?_ (Grow.refl _) hm hms
        (by scalar_tac) hel hkind ?_
        (WP.spec_mono (mapnode_extra toks hr s pos i i1 (by scalar_tac)
          (alloc.vec.Vec.new (Option tree.NodeId), alloc.vec.Vec.new tree.NodeId) none hg
          (by scalar_tac) hel hkind [] [] (meansO_nil _) (MeansAll.nil _)) (fun _ h => h))
      · intro n
        simp [mapChain, mapAlt0, mapAlt1, mapAlt2, mapAlt3, cx_seq, SQ_tok, hk0, hk1, hi', chooseNext, SQ_nil]
      · intro nodes id i' hi2 hmeans
        refine ⟨_, ?_, hmeans⟩
        rw [hi2]
        simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.mappingPatternAction]
    · rename_i hb2
      have hk1 := kindAt_of_not_at toks s i.val .Rbrace ht (fun h => hb2 (hbb2.mpr h))
      rw [hi'] at hk1
      have hC : mapChain st (specSrc src) (specToks toks) pos.val = fun n =>
          (cx st (specSrc src) (specToks toks) pos.val n mapAlt1).bind (chooseNext 1
            ((cx st (specSrc src) (specToks toks) pos.val n mapAlt2).bind (chooseNext 2
              ((cx st (specSrc src) (specToks toks) pos.val n mapAlt3).bind (chooseNext 3 (some .fail)))))) := by
        funext n
        simp [mapChain, mapAlt0, cx_seq, SQ_tok, hk0, hk1, chooseNext]
      rw [hC]
      exact (orElse_spec st toks src seeds pos x _ _ _ _ f 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val mapAlt1)
        (map_rest_alt st toks src seeds pos x f hf hfit he hr hn1 hk0 hT)
        (orElse_spec st toks src seeds pos x _ _ _ _ f 2 _
          (cx_mono st (specSrc src) (specToks toks) pos.val mapAlt2)
          (map_items_rest_alt st toks src seeds pos x f hf hfit he hr hn1 hk0 hI hT)
          (last_spec st toks src seeds pos x _ _ _ 3 _
            (map_items_only_alt st toks src seeds pos x f hf hfit he hr hn1 hk0 hI)))) s hg hml hm hms
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lbrace ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [mapChain, mapAlt0, mapAlt1, mapAlt2, mapAlt3, cx_seq, SQ_tok, hk', chooseNext])⟩

theorem map_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hI : SpecG st toks src .items_pattern pattern.parse_items_pattern x)
    (hT : RuleSpec st toks src .double_star_pattern pattern.parse_double_star_pattern x) :
    RawSpec st toks src .mapping_pattern mapRaw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .mapping_pattern mapRaw x pos s
    (mapChain st (specSrc src) (specToks toks) pos.val) (fun n => ?_) hg hml hm hms
    (map_alt_spec st toks src seeds pos x _ (by scalar_tac) hfit he hr hI hT)
  rw [chain_run st _ _ .mapping_pattern pos.val [mapAlt0, mapAlt1, mapAlt2] mapAlt3
    (mapping_not_leftRec st) (mapping_body st) n]
  rfl

theorem parse_mapping_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hI : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .items_pattern pattern.parse_items_pattern c)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .double_star_pattern pattern.parse_double_star_pattern c) :
    RuleSpec st toks src .mapping_pattern pattern.parse_mapping_pattern b := by
  rw [parse_mapping_pattern_eq]
  exact desc_rule_step st toks src .mapping_pattern mapRaw b
    (fun c hc => map_raw_step st toks src hr c (hI c hc) (hT c hc))

end seedbed_python.parser
