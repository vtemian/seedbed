import Proofs.Parser.StarTargetsSeveral
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tupleSeqBody : ListFn := orElseV tupleSeqSeveralFn tupleSeqCommaFn

theorem parse_star_targets_tuple_seq_eq :
    target.parse_star_targets_tuple_seq = viaDescendL tupleSeqBody := by
  funext src s pos x
  unfold target.parse_star_targets_tuple_seq viaDescendL tupleSeqBody orElseV tupleSeqSeveralFn tupleSeqCommaFn
  rfl

theorem star_targets_tuple_seq_body : Spec.pythonGrammar.body .star_targets_tuple_seq =
    .choice ([tupleSeqSeveralAlt] ++ [tupleSeqCommaAlt]) := rfl

theorem star_targets_tuple_seq_not_leftRec :
    Spec.pythonGrammar.leftRec .star_targets_tuple_seq = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem star_targets_tuple_seq_actions (toks : List Spec.Tok) (p : Nat) :
    (∀ q a items o, Spec.pythonGrammar.action src toks .star_targets_tuple_seq p q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) = .nodes (a :: Spec.seconds items)) ∧
    (∀ q a j, Spec.pythonGrammar.action src toks .star_targets_tuple_seq p q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .nodes [a]) := by
  refine ⟨fun q a items o => ?_, fun q a j => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.starTargetsTupleSeqAction]
  · simp [grammar_action, Spec.spineAction, Spec.starTargetsTupleSeqAction]

theorem star_targets_tuple_seq_raw_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .star_target target.parse_star_target x) :
    RawSpecL toks src .star_targets_tuple_seq tupleSeqBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold tupleSeqBody
  refine raw_of_altV toks src seeds .star_targets_tuple_seq _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseV_spec toks src seeds pos x tupleSeqSeveralFn tupleSeqCommaFn _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val tupleSeqSeveralAlt)
      (tuple_seq_several_alt toks src seeds pos x _
        (fun q a items o => (star_targets_tuple_seq_actions _ pos.val).1 q a items o)
        (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)
      (last_specV toks src seeds pos x _ _ _ 1 _
        (tuple_seq_comma_alt toks src seeds pos x _
          (fun q a j => (star_targets_tuple_seq_actions _ pos.val).2 q a j)
          (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)))
  rw [chain_run _ _ .star_targets_tuple_seq pos.val [tupleSeqSeveralAlt] tupleSeqCommaAlt
    (star_targets_tuple_seq_not_leftRec) (star_targets_tuple_seq_body) n]
  rfl

theorem parse_star_targets_tuple_seq_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .star_target target.parse_star_target c) :
    ListSpec toks src .star_targets_tuple_seq target.parse_star_targets_tuple_seq b := by
  rw [parse_star_targets_tuple_seq_eq]
  exact desc_list_step toks src .star_targets_tuple_seq tupleSeqBody b
    (fun c hc => star_targets_tuple_seq_raw_step toks src hr c (hS c hc))

end seedbed_python.parser
