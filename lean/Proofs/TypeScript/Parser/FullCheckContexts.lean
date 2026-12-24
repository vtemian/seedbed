import Proofs.TypeScript.Parser.FullCheckWrites
import Proofs.TypeScript.Check.FullPrivateName
import Proofs.TypeScript.Check.FullSuper
import Spec.TypeScript.Full.CheckContextRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem contexts_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (metaUse : hits.meta.view = Full.MetaCheck.result env v)
    (privateUse : hits.private_use.view = Full.PrivateCheck.result env v)
    (superUse : hits.super_use.Rel env v) :
    Implements env v Full.ContextCheck.entries (contexts hits) := by
  have a := @record_slot env v META_WRONG Full.MetaCheck.wrong _
    (by unfold META_WRONG; exact Full.ContextCheck.wrong_index)
    (congrArg Full.MetaCheck.Result.badName metaUse)
  have b := @record_slot env v META_DEFER Full.MetaCheck.defer _
    (by unfold META_DEFER; exact Full.ContextCheck.defer_index)
    (congrArg Full.MetaCheck.Result.missingCall metaUse)
  have c := @record_slot env v META_NEW_TARGET Full.MetaCheck.context _
    (by unfold META_NEW_TARGET; exact Full.ContextCheck.context_index)
    (congrArg Full.MetaCheck.Result.badTarget metaUse)
  have r := @record_slot env v PRIVATE_RESERVED Full.PrivateCheck.reserved _
    (by unfold PRIVATE_RESERVED; exact Full.ContextCheck.reserved_index)
    (congrArg Full.PrivateCheck.Result.reserved privateUse)
  have o := @record_slot env v PRIVATE_OUTSIDE Full.PrivateCheck.outside _
    (by unfold PRIVATE_OUTSIDE; exact Full.ContextCheck.outside_index)
    (congrArg Full.PrivateCheck.Result.outside privateUse)
  have m := @record_slot env v PRIVATE_MISPLACED Full.PrivateCheck.misplaced _
    (by unfold PRIVATE_MISPLACED; exact Full.ContextCheck.misplaced_index)
    (congrArg Full.PrivateCheck.Result.misplaced privateUse)
  have d := @record_slot env v SUPER_COMPUTED Full.SuperCheck.computed _
    (by unfold SUPER_COMPUTED; exact Full.ContextCheck.computed_index) superUse.computed
  have e := @record_slot env v SUPER_CALL Full.SuperCheck.call _
    (by unfold SUPER_CALL; exact Full.ContextCheck.call_index) superUse.call
  have f := @record_slot env v SUPER_MEMBER Full.SuperCheck.member _
    (by unfold SUPER_MEMBER; exact Full.ContextCheck.member_index) superUse.member
  have g := @record_slot env v SUPER_BASE Full.SuperCheck.base _
    (by unfold SUPER_BASE; exact Full.ContextCheck.base_index) superUse.base
  intro best answer prior
  rw [contexts]
  have combined := (a.append (b.append (c.append (r.append (o.append (m.append
    (d.append (e.append (f.append g))))))))) prior
  rw [show META_WRONG.val = 36 by unfold META_WRONG; rfl,
    show META_DEFER.val = 37 by unfold META_DEFER; rfl,
    show META_NEW_TARGET.val = 38 by unfold META_NEW_TARGET; rfl,
    show PRIVATE_RESERVED.val = 39 by unfold PRIVATE_RESERVED; rfl,
    show PRIVATE_OUTSIDE.val = 40 by unfold PRIVATE_OUTSIDE; rfl,
    show PRIVATE_MISPLACED.val = 41 by unfold PRIVATE_MISPLACED; rfl,
    show SUPER_COMPUTED.val = 42 by unfold SUPER_COMPUTED; rfl,
    show SUPER_CALL.val = 43 by unfold SUPER_CALL; rfl,
    show SUPER_MEMBER.val = 44 by unfold SUPER_MEMBER; rfl,
    show SUPER_BASE.val = 45 by unfold SUPER_BASE; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
