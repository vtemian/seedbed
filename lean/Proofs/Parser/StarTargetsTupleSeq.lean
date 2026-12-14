import Proofs.Parser.StarTargetsSeveral
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tupleSeqBody : ListFn := orElseV tupleSeqSeveralFn tupleSeqCommaFn

theorem parse_star_targets_tuple_seq_eq :
    target.parse_star_targets_tuple_seq = viaDescendL tupleSeqBody := by
  funext src s pos x
  unfold target.parse_star_targets_tuple_seq viaDescendL tupleSeqBody orElseV tupleSeqSeveralFn tupleSeqCommaFn
  rfl

theorem star_targets_tuple_seq_body (st : Spec.Stubs) : (Spec.grammar st).body .star_targets_tuple_seq =
    .choice ([tupleSeqSeveralAlt] ++ [tupleSeqCommaAlt]) := rfl

theorem star_targets_tuple_seq_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_targets_tuple_seq = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_targets_tuple_seq_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p : Nat) :
    (∀ q a items o, (Spec.grammar st).action src toks .star_targets_tuple_seq p q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) = .nodes (a :: Spec.seconds items)) ∧
    (∀ q a j, (Spec.grammar st).action src toks .star_targets_tuple_seq p q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .nodes [a]) := by
  refine ⟨fun q a items o => ?_, fun q a j => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starTargetsTupleSeqAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starTargetsTupleSeqAction]

theorem star_targets_tuple_seq_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_target target.parse_star_target x) :
    RawSpecL st toks src .star_targets_tuple_seq tupleSeqBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold tupleSeqBody
  refine raw_of_altV st toks src seeds .star_targets_tuple_seq _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseV_spec st toks src seeds pos x tupleSeqSeveralFn tupleSeqCommaFn _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val tupleSeqSeveralAlt)
      (tuple_seq_several_alt st toks src seeds pos x _
        (fun q a items o => (star_targets_tuple_seq_actions st _ pos.val).1 q a items o)
        (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)
      (last_specV st toks src seeds pos x _ _ _ 1 _
        (tuple_seq_comma_alt st toks src seeds pos x _
          (fun q a j => (star_targets_tuple_seq_actions st _ pos.val).2 q a j)
          (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)))
  rw [chain_run st _ _ .star_targets_tuple_seq pos.val [tupleSeqSeveralAlt] tupleSeqCommaAlt
    (star_targets_tuple_seq_not_leftRec st) (star_targets_tuple_seq_body st) n]
  rfl

theorem parse_star_targets_tuple_seq_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_target target.parse_star_target c) :
    ListSpec st toks src .star_targets_tuple_seq target.parse_star_targets_tuple_seq b := by
  rw [parse_star_targets_tuple_seq_eq]
  exact desc_list_step st toks src .star_targets_tuple_seq tupleSeqBody b
    (fun c hc => star_targets_tuple_seq_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
