import Proofs.Parser.PatPairRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem pairs_raw_step (R E : Spec.Rule) (which : pattern.PairItem) 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks) (x : Usize)
    (hbody : Spec.pythonGrammar.body R = .choice ([] ++ [pairsAlt E]))
    (hnl : Spec.pythonGrammar.leftRec R = false)
    (hrank : rank E < rank R)
    (hE : Spec.Rule.advances E = true)
    (hact : ∀ (toks : List Spec.Tok) (p q : Nat) (items : List (Spec.PTree Spec.Value)),
      Spec.pythonGrammar.action (specSrc src) toks R p q (.alt 0 (.seq [.list items])) =
        .pairs (Spec.pairKeys items) (Spec.pairValues items))
    (hK : SpecG toks src E (fun src s pos b => pattern.parse_pair_item src s pos b which) x) :
    RawSpecG toks src R (pairsBody which) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG toks src seeds R _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specG toks src seeds pos x _ _ _ 0 _
      (pairs_alt R E which toks src seeds pos x _ (by scalar_tac) (SeedsFit.lower hfit hrank) he hr hp
        hE hact hK))
  rw [chain_run _ _ R pos.val [] (pairsAlt E) hnl hbody n]
  rfl

theorem parse_items_pattern_eq :
    pattern.parse_items_pattern = viaDescendG (pairsBody .KeyValue) := by
  funext src s pos x
  unfold pattern.parse_items_pattern viaDescendG pairsBody pattern.gather_pairs
  rfl

theorem parse_keyword_patterns_eq :
    pattern.parse_keyword_patterns = viaDescendG (pairsBody .Keyword) := by
  funext src s pos x
  unfold pattern.parse_keyword_patterns viaDescendG pairsBody pattern.gather_pairs
  rfl

theorem pair_item_key_value (toks : alloc.vec.Vec token.Token) (src : Slice U8) (c : Usize)
    (h : SpecG toks src .key_value_pattern pattern.parse_key_value_pattern c) :
    SpecG toks src .key_value_pattern
      (fun src s pos b => pattern.parse_pair_item src s pos b .KeyValue) c := by
  have e : (fun src s pos b => pattern.parse_pair_item src s pos b .KeyValue) =
      pattern.parse_key_value_pattern := by
    funext src s pos b
    unfold pattern.parse_pair_item
    rfl
  rw [e]
  exact h

theorem pair_item_keyword (toks : alloc.vec.Vec token.Token) (src : Slice U8) (c : Usize)
    (h : SpecG toks src .keyword_pattern pattern.parse_keyword_pattern c) :
    SpecG toks src .keyword_pattern
      (fun src s pos b => pattern.parse_pair_item src s pos b .Keyword) c := by
  have e : (fun src s pos b => pattern.parse_pair_item src s pos b .Keyword) =
      pattern.parse_keyword_pattern := by
    funext src s pos b
    unfold pattern.parse_pair_item
    rfl
  rw [e]
  exact h

theorem parse_items_pattern_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hK : ∀ c, c.val + 1 = b.val →
      SpecG toks src .key_value_pattern pattern.parse_key_value_pattern c) :
    SpecG toks src .items_pattern pattern.parse_items_pattern b := by
  rw [parse_items_pattern_eq]
  exact desc_g_step toks src .items_pattern (pairsBody .KeyValue) b
    (fun c hc => pairs_raw_step .items_pattern .key_value_pattern .KeyValue toks src hr c rfl
      (by simp [grammar_leftRec, Spec.Rule.leftRecursive])
      (by decide) rfl
      (fun toks p q items => by
        simp [grammar_action, Spec.spineAction, Spec.itemsPatternAction])
      (pair_item_key_value toks src c (hK c hc)))

theorem parse_keyword_patterns_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hK : ∀ c, c.val + 1 = b.val →
      SpecG toks src .keyword_pattern pattern.parse_keyword_pattern c) :
    SpecG toks src .keyword_patterns pattern.parse_keyword_patterns b := by
  rw [parse_keyword_patterns_eq]
  exact desc_g_step toks src .keyword_patterns (pairsBody .Keyword) b
    (fun c hc => pairs_raw_step .keyword_patterns .keyword_pattern .Keyword toks src hr c rfl
      (by simp [grammar_leftRec, Spec.Rule.leftRecursive])
      (by decide) rfl
      (fun toks p q items => by
        simp [grammar_action, Spec.spineAction, Spec.itemsPatternAction])
      (pair_item_keyword toks src c (hK c hc)))

end seedbed_python.parser
