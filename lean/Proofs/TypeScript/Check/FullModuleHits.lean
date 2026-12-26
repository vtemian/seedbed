import Proofs.TypeScript.Check.FullGenericHits
import Proofs.TypeScript.Check.FullChoiceModifierCheck
import Proofs.TypeScript.Check.FullChoiceMemberModifier
import Proofs.TypeScript.Check.FullChoiceModulePlacement
import Proofs.TypeScript.Check.FullChoiceAmbientCheck
import Proofs.TypeScript.Check.FullChoiceNamespaceCheck
import Proofs.TypeScript.Check.FullChoiceImportClauseCheck
import Proofs.TypeScript.Check.FullChoiceImportArgument
import Proofs.TypeScript.Check.FullChoiceAmbientModuleCheck
import Proofs.TypeScript.Check.FullChoiceAttributeCheck
import Proofs.TypeScript.Check.FullChoiceClassMemberCheck
import Proofs.TypeScript.Check.FullChoiceOverloadCheck
import Spec.TypeScript.Full.CheckFlowRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure MemberHits (env : Full.CheckEnv) (v : Full.Visit) (m : Members) : Prop where
  modifiers : AllHits m.modifiers (Full.ChoiceModifierCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  member : AllHits m.member_modifier (Full.ChoiceMemberModifier.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  pair : AllHits m.class_member (Full.ChoiceClassMemberCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

def memberRanks : Full.RankedChecks :=
  Full.ChoiceModifierCheck.group.entries ++ (Full.ChoiceMemberModifier.group.entries ++
    Full.ChoiceClassMemberCheck.group.entries)

theorem member_entries (rest : Full.RankedChecks) :
    Full.FlowCheck.members.entries ++ rest =
      memberRanks ++ (Full.ChoiceOverloadCheck.group.entries ++ rest) := by
  simp only [Full.FlowCheck.members, memberRanks, Full.CheckSegment.append,
    Full.CheckSegment.ofGroup, List.append_assoc]

theorem MemberHits.apply {env : Full.CheckEnv} {v : Full.Visit} {m : Members}
    (hits : MemberHits env v m) :
    Implements env v memberRanks (members m) := by
  have modifiers : Implements env v Full.ChoiceModifierCheck.group.entries
      (fun best => earlier best m.modifiers) := AllHits.apply hits.modifiers
  have member : Implements env v Full.ChoiceMemberModifier.group.entries
      (fun best => earlier best m.member_modifier) := AllHits.apply hits.member
  have pair : Implements env v Full.ChoiceClassMemberCheck.group.entries
      (fun best => earlier best m.class_member) := AllHits.apply hits.pair
  intro x y previous
  rw [members]
  exact (modifiers.append (member.append pair)) previous

structure ModuleHits (env : Full.CheckEnv) (v : Full.Visit)
    (a b m c d e t : Option Issue) : Prop where
  placement : AllHits a (Full.ChoiceModulePlacement.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  ambient : AllHits b (Full.ChoiceAmbientCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  ambientModule : AllHits m (Full.ChoiceAmbientModuleCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  namespaces : AllHits c (Full.ChoiceNamespaceCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  clause : AllHits d (Full.ChoiceImportClauseCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  argument : AllHits e (Full.ChoiceImportArgument.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  attributes : AllHits t (Full.ChoiceAttributeCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem ModuleHits.apply {env : Full.CheckEnv} {v : Full.Visit} {a b m c d e t : Option Issue}
    (hits : ModuleHits env v a b m c d e t) :
    Implements env v Full.FlowCheck.modules.entries (fun best => do
      let best ← earlier best a
      let best ← earlier best b
      let best ← earlier best m
      let best ← earlier best c
      let best ← earlier best d
      let best ← earlier best e
      earlier best t) := by
  have placement : Implements env v Full.ChoiceModulePlacement.group.entries
      (fun best => earlier best a) :=
    AllHits.apply hits.placement
  have ambient : Implements env v Full.ChoiceAmbientCheck.group.entries
      (fun best => earlier best b) :=
    AllHits.apply hits.ambient
  have ambientModule : Implements env v Full.ChoiceAmbientModuleCheck.group.entries
      (fun best => earlier best m) :=
    AllHits.apply hits.ambientModule
  have attributes : Implements env v Full.ChoiceAttributeCheck.group.entries
      (fun best => earlier best t) :=
    AllHits.apply hits.attributes
  have namespaces : Implements env v Full.ChoiceNamespaceCheck.group.entries
      (fun best => earlier best c) :=
    AllHits.apply hits.namespaces
  have clause : Implements env v Full.ChoiceImportClauseCheck.group.entries
      (fun best => earlier best d) :=
    AllHits.apply hits.clause
  have argument : Implements env v Full.ChoiceImportArgument.group.entries
      (fun best => earlier best e) :=
    AllHits.apply hits.argument
  intro x y previous
  exact (placement.append (ambient.append (ambientModule.append (namespaces.append
    (clause.append (argument.append attributes)))))) previous

end seedbed_typescript.parser.full.checked
