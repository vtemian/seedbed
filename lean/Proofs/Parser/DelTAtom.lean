import Proofs.Parser.NameCtxProd
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def delTAtomRest : RuleFn :=
  orElse (parenGen target.parse_del_target) (orElse delTupleBody delListBody)

def delTAtomBody : RuleFn := tokElse .Name (nameCtxProd .Del) delTAtomRest

theorem del_paren_eq : target.del_parenthesized = parenGen target.parse_del_target := by
  funext src s pos x
  unfold target.del_parenthesized parenGen
  rfl

theorem del_tuple_eq : target.del_tuple = delTupleBody := by
  funext src s pos x
  unfold target.del_tuple delTupleBody delTupleTail
  rfl

theorem del_list_eq : target.del_list = delListBody := by
  funext src s pos x
  unfold target.del_list delListBody delListTail
  rfl

theorem parse_del_t_atom_eq : target.parse_del_t_atom = viaDescend delTAtomBody := by
  funext src s pos x
  unfold target.parse_del_t_atom viaDescend delTAtomBody tokElse delTAtomRest orElse nameCtxProd
  rw [del_paren_eq, del_tuple_eq, del_list_eq]
  rfl

theorem del_t_atom_body (st : Spec.Stubs) : (Spec.grammar st).body .del_t_atom =
    .choice ([.seq [.tok .Name], .seq [.tok .Lpar, .ref .del_target, .tok .Rpar], delTupleAlt] ++
      [delListAlt]) := rfl

theorem del_t_atom_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .del_t_atom = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem del_t_atom_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hT : RuleSpec st toks src .del_target target.parse_del_target x)
    (hD : ListSpec st toks src .del_targets target.parse_del_targets x) :
    RawSpec st toks src .del_t_atom delTAtomBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold delTAtomBody delTAtomRest
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have c3 := last_spec st toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 3
    (ActQ st (specSrc src) (specToks toks) .del_t_atom pos.val)
    (delList_alt st toks src seeds pos x _ hf hfit he hp hr hD)
  have c2 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 2
    (ActQ st (specSrc src) (specToks toks) .del_t_atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (delTuple_alt st toks src seeds pos x _ hf hfit he hp hr hD) c3
  have c1 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ st (specSrc src) (specToks toks) .del_t_atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (paren_gen_alt st toks src seeds .del_t_atom .del_target 1 _
      (fun p q a b v => by
        simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.delTAtomAction])
      pos x _ hf hfit he hp hT) c2
  have c0 := tok_else_spec st toks src seeds pos x .Name kind_name (by simp [Spec.isLayoutKind])
    (nameCtxProd .Del) (fun sp => .name .Del sp) _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ st (specSrc src) (specToks toks) .del_t_atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.delTAtomAction, tokSpan_spec toks pos.val hp], hm'⟩)
    (name_ctx_prod .Del toks) c1
  refine raw_of_alt st toks src seeds .del_t_atom _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .del_t_atom pos.val
    [.seq [.tok .Name], .seq [.tok .Lpar, .ref .del_target, .tok .Rpar], delTupleAlt] delListAlt
    (del_t_atom_not_leftRec st) (del_t_atom_body st) n]
  rfl

theorem parse_del_t_atom_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .del_target target.parse_del_target c)
    (hD : ∀ c, c.val + 1 = b.val → ListSpec st toks src .del_targets target.parse_del_targets c) :
    RuleSpec st toks src .del_t_atom target.parse_del_t_atom b := by
  rw [parse_del_t_atom_eq]
  exact desc_rule_step st toks src .del_t_atom delTAtomBody b
    (fun c hc => del_t_atom_raw_step st toks src hr c (hT c hc) (hD c hc))

end seedbed_python.parser
