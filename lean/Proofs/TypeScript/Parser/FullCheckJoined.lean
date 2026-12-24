import Proofs.TypeScript.Parser.FullCheckAbrupt
import Proofs.TypeScript.Parser.FullCheckContexts
import Proofs.TypeScript.Parser.FullCheckWrites
import Spec.TypeScript.Full.CheckFlowRank
import Proofs.TypeScript.Check.FullMethodHits
import Proofs.TypeScript.Parser.FullCheckOperator
import Proofs.TypeScript.Parser.FullCheckTuples
import Proofs.TypeScript.Parser.FullCheckIndexGroup
import Spec.TypeScript.Full.CheckJoinedRank
import Spec.TypeScript.Full.CheckJoinedTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack source_file

structure Candidates.Rel (hits : Candidates) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  abrupt : hits.abrupt.Rel env v
  loopHead : hits.loop_head.Rel env v
  assign : hits.assignment_target.Rel (Full.WriteCheck.invalid.run env v)
    (Full.WriteCheck.optional.run env v)
  update : hits.update_target.Rel (Full.WriteCheck.badUpdate.run env v)
    (Full.WriteCheck.optionalUpdate.run env v)
  loopTarget : hits.loop_target.Rel (Full.LoopCheck.invalid.run env v)
    (Full.LoopCheck.optional.run env v)
  operators : hits.operators.Rel env v
  metaUse : hits.meta.view = Full.MetaCheck.result env v
  superUse : hits.super_use.Rel env v
  signatures : SignatureHits env v hits.parameters hits.receiver hits.accessor
  methods : MethodHits env v hits.ctor hits.method hits.generator
  tuples : hits.tuples.Rel env v
  indices : hits.indices.Exact (Full.IndexCheck.ranks.filterMap (Full.SyntaxCheck.issue env v))
  dialect : Winner hits.dialect (Full.firstIssue
    ((Full.rankedChecks Full.DialectCheck.active).filterMap (Full.SyntaxCheck.issue env v)))

theorem Candidates.Rel.suffix {hits : Candidates} {env : Full.CheckEnv} {v : Full.Visit}
    (rel : hits.Rel env v) :
    ∃ tail, Winner hits.dialect tail ∧ tail.toList =
      (Full.rankedChecks Full.DialectCheck.active).filterMap (Full.SyntaxCheck.issue env v) :=
  ⟨_, rel.dialect, Full.JoinedCheck.tail_issues env v⟩

theorem merge_local_spec {hits : Candidates} {env : Full.CheckEnv} {v : Full.Visit}
    (rel : hits.Rel env v) :
    Implements env v (Full.rankedChecks Full.FlowCheck.active) (merge_local hits) := by
  have tail : Implements env v (Full.rankedChecks Full.DialectCheck.active)
      (fun best => earlier best hits.dialect) := by
    intro b a previous
    rw [Full.runRanked_eq]
    exact earlier_spec previous rel.dialect
  have jump := @jumps_spec env v _ rel.abrupt
  have start := @abrupt_spec env v _ rel.abrupt
  have loops := @loop_heads_spec env v _ rel.loopHead
  have write := @writes_spec env v hits rel.assign rel.update
  have refs := @loop_targets_spec env v _ rel.loopTarget
  have op := @operators_spec env v _ rel.operators
  have current := @contexts_spec env v hits rel.metaUse rel.superUse
  have tuple := @tuples_spec env v _ rel.tuples
  have idx := @indices_spec env v _ rel.indices
  have signatureGroup : Implements env v Full.SignatureCheck.signatures.entries
      (signatures hits) := by
    intro b a previous
    rw [signatures]
    exact rel.signatures.append previous
  have methodGroup : Implements env v Full.MethodCheck.methods.entries (methods hits) := by
    intro b a previous
    rw [methods]
    exact rel.methods.apply previous
  rw [Full.FlowCheck.ranked, Full.IndexCheck.ranked]
  intro b a previous
  rw [merge_local]
  have afterIssues := @Implements.append env v _ _ _ _ signatureGroup (methodGroup.append
    (tuple.append (idx.append tail)))
  have later := @Implements.append env v _ _ _ _ op (current.append afterIssues)
  exact (jump.append (start.append (loops.append (write.append (refs.append later))))) previous

variable {src : Slice U8} {x : SourceFile}

theorem candidates_spec (all : check_view.Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : check_view.At (specSource src) x h n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) :
    Suite.candidates ⟨src, x⟩ h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [Suite.candidates]
  apply WP.spec_bind (abrupt_candidates_spec all node path env bytes kind)
  intro abrupt abruptHit
  apply WP.spec_bind (check.loop_head.check_loop_head_using src all node path env bytes kind external)
  intro heads headsHit
  apply WP.spec_bind (check.write.check_assignment_target_using src all node path env bytes kind)
  intro assign assignHit
  apply WP.spec_bind (check.write.check_update_target_using src all node env bytes kind
    (Full.CheckCursor.path fs))
  intro update updateHit
  apply WP.spec_bind (check.reference.check_loop_target_using src all node env bytes kind
    (Full.CheckCursor.path fs))
  intro targets targetsHit
  apply WP.spec_bind (check.operator.check_operator_check_using src all node path env bytes kind)
  intro op opHit
  apply WP.spec_bind (check.meta.check_meta_check_using src all node path env bytes)
  intro metaUse metaHit
  apply WP.spec_bind (check.super_check.check_super_check_using all node path env)
  intro superUse superHit
  apply WP.spec_bind (check.parameter_check.check_parameter_check_ready all node path env)
  intro parameters hp
  apply WP.spec_bind (check.receiver_check.check_receiver_check_ready all node path env bytes)
  intro receiver hr
  apply WP.spec_bind (check.accessor_check.check_accessor_check_ready all node path env bytes)
  intro accessor ha
  have signatures : SignatureHits env ⟨n, Full.CheckCursor.path fs⟩ parameters receiver accessor :=
    ⟨Reports.exact_hits Full.ChoiceParameterCheck.registered hp,
     Reports.exact_hits Full.ChoiceReceiverCheck.registered hr,
     Reports.exact_hits Full.ChoiceAccessorCheck.registered ha⟩
  apply WP.spec_bind (check.constructor_check.plan.check_constructor_check_using all node env
    (Full.CheckCursor.path fs))
  intro ctor hc
  apply WP.spec_bind (check.method_check.check_method_check_ready all node path env bytes)
  intro method hm
  apply WP.spec_bind (check.generator_check.check_generator_check_ready all node path env hm)
  intro generator hg
  have methods : MethodHits env ⟨n, Full.CheckCursor.path fs⟩ ctor method generator :=
    ⟨Reports.exact_hits Full.ChoiceConstructorCheck.registered hc,
     Reports.exact_hits Full.ChoiceMethodCheck.registered hm,
     Reports.exact_hits Full.ChoiceGeneratorCheck.registered hg⟩
  apply WP.spec_bind (check.tuple.check_tuple_check_using all node env (Full.CheckCursor.path fs))
  intro tuple tupleHit
  apply WP.spec_bind (index_candidates_spec all node path env)
  intro idx idxHit
  apply WP.spec_bind (evaluate_spec all node env bytes kind (Full.CheckCursor.path fs) Winner.none)
  intro last lastHit
  rw [Full.runRanked_eq] at lastHit
  exact (WP.spec_ok _).mpr
    ⟨abruptHit, headsHit, assignHit, updateHit, targetsHit, opHit, metaHit, superHit,
     signatures, methods, tupleHit, idxHit, lastHit⟩

def grouped (src : Slice U8) (x : SourceFile) : Operations :=
  ⟨check_view.next x, fun h s =>
    Prepared.applyTo (Suite.candidates ⟨src, x⟩ h s) merge_local⟩

theorem group_sound (all : check_view.Complete (specSource src) x)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) :
    Sound (grouped src x) (check_view.projection (specSource src) x)
      (Full.visitBest (Full.rankedChecks Full.FlowCheck.active) env) := by
  refine Sound.independent ?_ Full.FlowCheck.independent ?_
  · intro h n c edges node suffix
    exact check_view.next_spec all node suffix
  · intro h n s fs node path
    have ready : Prepared env ⟨n, Full.CheckCursor.path fs⟩
        (Full.rankedChecks Full.FlowCheck.active) (Suite.candidates ⟨src, x⟩ h s)
        merge_local := by
      apply WP.spec_mono (candidates_spec all node path env bytes kind external)
      exact fun _ valid => merge_local_spec valid
    intro b a previous
    exact ready.implements previous

end seedbed_typescript.parser.full.checked
