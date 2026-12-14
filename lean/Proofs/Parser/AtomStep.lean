import Proofs.Parser.Atom
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem atom_body (st : Spec.Stubs) : (Spec.grammar st).body .atom =
    .choice ([.seq [.tok .Name], .seq [.tok .KwTrue], .seq [.tok .KwFalse], .seq [.tok .KwNone],
      .seq [stringsAhead, .ref .strings], .seq [.tok .Number],
      .seq [.ahead (.tok .Lpar), .choice [.ref .tuple, .ref .group, .ref .genexp]],
      .seq [.ahead (.tok .Lsqb), .choice [.ref .list, .ref .listcomp]],
      .seq [.ahead (.tok .Lbrace), .choice [.ref .dict, .ref .set, .ref .dictcomp, .ref .setcomp]]] ++
      [.seq [.tok .Ellipsis]]) := rfl

theorem atom_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .atom = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem atom_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .strings string.parse_strings x)
    (hT : RuleSpec st toks src .tuple expression.parse_tuple x)
    (hG : RuleSpec st toks src .group expression.parse_group x)
    (hGe : RuleSpec st toks src .genexp expression.parse_genexp x)
    (hL : RuleSpec st toks src .list expression.parse_list x)
    (hLc : RuleSpec st toks src .listcomp expression.parse_listcomp x)
    (hD : RuleSpec st toks src .dict expression.parse_dict x)
    (hSe : RuleSpec st toks src .set expression.parse_set x)
    (hDc : RuleSpec st toks src .dictcomp expression.parse_dictcomp x)
    (hSc : RuleSpec st toks src .setcomp expression.parse_setcomp x) :
    RawSpec st toks src .atom atomBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold atomBody
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have hlow : ∀ R : Spec.Rule, rank R < rank .atom → SeedsFit R seeds pos.val :=
    fun R h => SeedsFit.lower hfit h
  have acts := atom_actions (src := specSrc src) st (specToks toks)
  have hQ : ∀ i, (i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8) → ∀ nodes t hit,
      ((∃ t', t = .seq [.empty, t'] ∧ ∃ v, t' = .val (.node v) ∧ Means nodes hit.value v) ∨
       (∃ t', t = .seq [.empty, t'] ∧ ∃ j v, t' = .alt j (.val (.node v)) ∧ Means nodes hit.value v)) →
      ActQ st (specSrc src) (specToks toks) .atom pos.val nodes (.alt i t) hit := by
    intro i hi nodes t hit h
    rcases h with ⟨t', rfl, v, rfl, hm'⟩ | ⟨t', rfl, j, v, rfl, hm'⟩
    · exact ⟨v, (acts pos.val hit.«end».val 0).2.2.2.2.2.2.1 i hi v, hm'⟩
    · exact ⟨v, (acts pos.val hit.«end».val 0).2.2.2.2.2.2.2 i hi j v, hm'⟩
  have c9 := tok_else_spec st toks src seeds pos x .Ellipsis
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    (constProd .Ellipsis) _ noMatchFn (fun _ => some .fail) ((x.val + 1) / 2 - 1) 9
    (ActQ st (specSrc src) (specToks toks) .atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [he', (acts _ _ _).2.2.2.2.2.1,
      extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])], hm'⟩)
    (const_prod toks .Ellipsis .Ellipsis rfl) (noMatch_alt st toks src seeds pos x _ _)
  have c8 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 8
    (ActQ st (specSrc src) (specToks toks) .atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (AltSpec.mono st toks src seeds pos _ x _ _ (fun nodes t hit h => hQ 8 (by simp) nodes _ hit (Or.inr h))
      (choice_alt st toks src seeds pos x .Lbrace
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (.dict, expression.parse_dict)
        [(.set, expression.parse_set), (.dictcomp, expression.parse_dictcomp),
          (.setcomp, expression.parse_setcomp)] _ hf he hp
        (fun y hy => hlow _ (by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp [rank]))
        (fun y hy => by
          simp at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [hD, hSe, hDc, hSc])))
    c9
  have c7 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 7
    (ActQ st (specSrc src) (specToks toks) .atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (AltSpec.mono st toks src seeds pos _ x _ _ (fun nodes t hit h => hQ 7 (by simp) nodes _ hit (Or.inr h))
      (choice_alt st toks src seeds pos x .Lsqb
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (.list, expression.parse_list) [(.listcomp, expression.parse_listcomp)] _ hf he hp
        (fun y hy => hlow _ (by simp at hy; rcases hy with rfl | rfl <;> simp [rank]))
        (fun y hy => by
          simp at hy
          rcases hy with rfl | rfl
          exacts [hL, hLc])))
    c8
  have c6 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 6
    (ActQ st (specSrc src) (specToks toks) .atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (AltSpec.mono st toks src seeds pos _ x _ _ (fun nodes t hit h => hQ 6 (by simp) nodes _ hit (Or.inr h))
      (choice_alt st toks src seeds pos x .Lpar
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (.tuple, expression.parse_tuple)
        [(.group, expression.parse_group), (.genexp, expression.parse_genexp)] _ hf he hp
        (fun y hy => hlow _ (by simp at hy; rcases hy with rfl | rfl | rfl <;> simp [rank]))
        (fun y hy => by
          simp at hy
          rcases hy with rfl | rfl | rfl
          exacts [hT, hG, hGe])))
    c7
  have c5 := tok_else_spec st toks src seeds pos x .Number
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    numProd _ _ _ ((x.val + 1) / 2 - 1) 5 (ActQ st (specSrc src) (specToks toks) .atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [he', (acts _ _ _).2.2.2.2.1, tokSpan_spec toks pos.val hp], hm'⟩)
    (num_prod toks) c6
  have c4 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 4
    (ActQ st (specSrc src) (specToks toks) .atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (AltSpec.mono st toks src seeds pos _ x _ _ (fun nodes t hit h => hQ 4 (by simp) nodes _ hit (Or.inl h))
      (strings_alt st toks src seeds pos x _ _ _
        (ref_alt st toks src seeds .strings _ pos x _ hf (hlow _ (by simp [rank])) he hp hS)))
    c5
  have c3 := tok_else_spec st toks src seeds pos x .KwNone
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    (constProd .None) _ _ _ ((x.val + 1) / 2 - 1) 3 (ActQ st (specSrc src) (specToks toks) .atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [he', (acts _ _ _).2.2.2.1,
      extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])], hm'⟩)
    (const_prod toks .None .None rfl) c4
  have c2 := tok_else_spec st toks src seeds pos x .KwFalse
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    (constProd .False) _ _ _ ((x.val + 1) / 2 - 1) 2 (ActQ st (specSrc src) (specToks toks) .atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [he', (acts _ _ _).2.2.1,
      extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])], hm'⟩)
    (const_prod toks .False .False rfl) c3
  have c1 := tok_else_spec st toks src seeds pos x .KwTrue
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    (constProd .True) _ _ _ ((x.val + 1) / 2 - 1) 1 (ActQ st (specSrc src) (specToks toks) .atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [he', (acts _ _ _).2.1,
      extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])], hm'⟩)
    (const_prod toks .True .True rfl) c2
  have c0 := tok_else_spec st toks src seeds pos x .Name kind_name (by simp [Spec.isLayoutKind])
    nameProd _ _ _ ((x.val + 1) / 2 - 1) 0 (ActQ st (specSrc src) (specToks toks) .atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [(acts _ _ _).1, tokSpan_spec toks pos.val hp], hm'⟩)
    (name_prod toks) c1
  refine raw_of_alt st toks src seeds .atom _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .atom pos.val _ (.seq [.tok .Ellipsis]) (atom_not_leftRec st) (atom_body st) n]
  rfl

theorem parse_atom_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .strings string.parse_strings c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .tuple expression.parse_tuple c)
    (hG : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .group expression.parse_group c)
    (hGe : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .genexp expression.parse_genexp c)
    (hL : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .list expression.parse_list c)
    (hLc : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .listcomp expression.parse_listcomp c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .dict expression.parse_dict c)
    (hSe : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .set expression.parse_set c)
    (hDc : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .dictcomp expression.parse_dictcomp c)
    (hSc : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .setcomp expression.parse_setcomp c) :
    RuleSpec st toks src .atom expression.parse_atom b := by
  rw [parse_atom_eq]
  exact desc_rule_step st toks src .atom atomBody b
    (fun c hc => atom_raw_step st toks src hr c (hS c hc) (hT c hc) (hG c hc) (hGe c hc) (hL c hc)
      (hLc c hc) (hD c hc) (hSe c hc) (hDc c hc) (hSc c hc))

end seedbed_python.parser
