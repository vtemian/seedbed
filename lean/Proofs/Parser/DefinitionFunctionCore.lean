import Proofs.Parser.DefinitionFunctionHead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fnAltOf (toks : List Spec.Tok) (p : Nat) : Spec.Peg Spec.Rule :=
  if Spec.kindAt toks p = some .KwAsync then fnAlt1 else fnAlt0

def fnIdx (toks : List Spec.Tok) (p : Nat) : Nat :=
  if Spec.kindAt toks p = some .KwAsync then 1 else 0

theorem fn_core (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hP : RuleSpec st toks src .params parameter.parse_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hF : RuleSpec st toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (decs : Slice tree.NodeId) (dv : List Spec.Node) (s : Parser) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmd : MeansAll (viewOf s) decs.val dv) :
    definition.function_with_decorators src s pos x decs ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => cx st (specSrc src) (specToks toks) pos.val n (fnAltOf (specToks toks) pos.val)) f
        (FunQ st (specSrc src) (specToks toks) pos.val (fnIdx (specToks toks) pos.val) dv) s r s' ⦄ := by
  have ht := hg.1
  unfold definition.function_with_decorators
  step with at_kind_spec s pos .KwAsync
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  cases b with
  | true =>
    obtain ⟨hlt, hkk⟩ := hb.mp rfl
    have hk := kindAt_of_at toks s pos.val .KwAsync ht hlt hkk
    have e1 : fnAltOf (specToks toks) pos.val = fnAlt1 := by simp [fnAltOf, hk]
    have e2 : fnIdx (specToks toks) pos.val = 1 := by simp [fnIdx, hk]
    simp only [↓reduceIte]
    step as ⟨d, hd⟩
    refine WP.spec_mono (fn_from_def_spec st toks src seeds hr pos x d f hf hfit he hL hP hE hF hB s decs
      true 1 dv [.tok pos.val] (by scalar_tac) hg hml hmem hms hmd
      (fun tv optT lp rp ps av hT hP' => by
        simpa using fn_act_async st (specSrc src) (specToks toks) pos.val d.val (d.val + 1) tv optT lp rp ps
          av hT hP')) ?_
    rintro ⟨r2, s2⟩ ⟨t1, t2, t3, t4, t5, t6⟩
    rw [hd] at t6
    rw [e1, e2]
    have t6' : Agree (fun n => SQ st (specSrc src) (specToks toks) n
        (.tok .KwAsync :: .tok .KwDef :: .tok .Name :: fnRest) [] pos.val) f
        (FunQ st (specSrc src) (specToks toks) pos.val 1 dv (viewOf s2)) (viewOf s2).Big r2 :=
      lift_tok st _ _ _ _ _ _ _ hk t6
    exact ⟨t1, t2, t3, t4, t5, t6'⟩
  | false =>
    have hk := kindAt_of_not_at toks s pos.val .KwAsync ht (fun h => by simpa using hb.mpr h)
    have e1 : fnAltOf (specToks toks) pos.val = fnAlt0 := by simp [fnAltOf, hk]
    have e2 : fnIdx (specToks toks) pos.val = 0 := by simp [fnIdx, hk]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine WP.spec_mono (fn_from_def_spec st toks src seeds hr pos x pos f hf hfit he hL hP hE hF hB s decs
      false 0 dv [] (Nat.le_refl _) hg hml hmem hms hmd
      (fun tv optT lp rp ps av hT hP' => by
        simpa using fn_act_sync st (specSrc src) (specToks toks) pos.val (pos.val + 1) tv optT lp rp ps
          av hT hP')) ?_
    rintro ⟨r2, s2⟩ ⟨t1, t2, t3, t4, t5, t6⟩
    rw [e1, e2]
    exact ⟨t1, t2, t3, t4, t5, t6⟩

end seedbed_python.parser
