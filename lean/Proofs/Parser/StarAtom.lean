import Proofs.Parser.StarAtomParen
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starAtomRest : RuleFn := orElse parenBody (orElse starTgtTupleBody starListBody)

def starAtomBody : RuleFn := tokElse .Name starNameProd starAtomRest

theorem paren_eq : target.parenthesized_target = parenBody := by
  funext src s pos x
  unfold target.parenthesized_target parenBody
  rfl

theorem starTgtTuple_eq : target.tuple_target = starTgtTupleBody := by
  funext src s pos x
  unfold target.tuple_target starTgtTupleBody starTgtTupleTail
  rfl

theorem starList_eq : target.list_target = starListBody := by
  funext src s pos x
  unfold target.list_target starListBody starListTail
  rfl

theorem parse_star_atom_eq : target.parse_star_atom = viaDescend starAtomBody := by
  funext src s pos x
  unfold target.parse_star_atom viaDescend starAtomBody tokElse starAtomRest orElse starNameProd
  rw [paren_eq, starTgtTuple_eq, starList_eq]
  rfl

theorem star_atom_body (st : Spec.Stubs) : (Spec.grammar st).body .star_atom =
    .choice ([.seq [.tok .Name], parenAlt, starTgtTupleAlt] ++ [starListAlt]) := rfl

theorem star_atom_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .star_atom = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem starNameAction (st : Spec.Stubs) (toks : List Spec.Tok) (p q k : Nat) :
    (Spec.grammar st).action src toks .star_atom p q (.alt 0 (.seq [.tok k])) =
      .node (.name .Store (Spec.tokSpan toks k)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starAtomAction]

theorem star_atom_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hT : RuleSpec st toks src .target_with_star_atom target.parse_target_with_star_atom x)
    (hTs : ListSpec st toks src .star_targets_tuple_seq target.parse_star_targets_tuple_seq x)
    (hLs : ListSpec st toks src .star_targets_list_seq target.parse_star_targets_list_seq x) :
    RawSpec st toks src .star_atom starAtomBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starAtomBody starAtomRest
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have c3 := last_spec st toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 3
    (ActQ st (specSrc src) (specToks toks) .star_atom pos.val)
    (starList_alt st toks src seeds pos x _ hf hfit he hp hr hLs)
  have c2 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 2
    (ActQ st (specSrc src) (specToks toks) .star_atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (starTgtTuple_alt st toks src seeds pos x _ hf hfit he hp hr hTs) c3
  have c1 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ st (specSrc src) (specToks toks) .star_atom pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (paren_alt st toks src seeds pos x _ hf hfit he hp hT) c2
  have c0 := tok_else_spec st toks src seeds pos x .Name kind_name (by simp [Spec.isLayoutKind])
    starNameProd (fun sp => .name .Store sp) _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ st (specSrc src) (specToks toks) .star_atom pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by rw [starNameAction, tokSpan_spec toks pos.val hp], hm'⟩)
    (starName_prod toks) c1
  refine raw_of_alt st toks src seeds .star_atom _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .star_atom pos.val [.seq [.tok .Name], parenAlt, starTgtTupleAlt] starListAlt
    (star_atom_not_leftRec st) (star_atom_body st) n]
  rfl

theorem parse_star_atom_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .target_with_star_atom target.parse_target_with_star_atom c)
    (hTs : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .star_targets_tuple_seq target.parse_star_targets_tuple_seq c)
    (hLs : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .star_targets_list_seq target.parse_star_targets_list_seq c) :
    RuleSpec st toks src .star_atom target.parse_star_atom b := by
  rw [parse_star_atom_eq]
  exact desc_rule_step st toks src .star_atom starAtomBody b
    (fun c hc => star_atom_raw_step st toks src hr c (hT c hc) (hTs c hc) (hLs c hc))

end seedbed_python.parser
