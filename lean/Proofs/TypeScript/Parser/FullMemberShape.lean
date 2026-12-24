import Proofs.TypeScript.Parser.FullMeaning
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.full

open Spec.TypeScript

inductive MemberShape : Full.Node → Prop where
  | classStaticBlockDeclaration {span fields flags} : MemberShape (.mk span .classStaticBlockDeclaration fields flags)
  | «constructor» {span fields flags} : MemberShape (.mk span .«constructor» fields flags)
  | methodDeclaration {span fields flags} : MemberShape (.mk span .methodDeclaration fields flags)
  | propertyDeclaration {span fields flags} : MemberShape (.mk span .propertyDeclaration fields flags)
  | indexSignature {span fields flags} : MemberShape (.mk span .indexSignature fields flags)
  | getAccessor {span fields flags} : MemberShape (.mk span .getAccessor fields flags)
  | setAccessor {span fields flags} : MemberShape (.mk span .setAccessor fields flags)
  | propertySignature {span fields flags} : MemberShape (.mk span .propertySignature fields flags)
  | methodSignature {span fields flags} : MemberShape (.mk span .methodSignature fields flags)

variable {src : Source} {t : Table} {span : Span} {flags : Full.Flags}
  {mods : Items} {i : NodeId} {v : Full.Node}

theorem resolveModifiedClass_shape {declared : Bool}
    (h : resolveModifiedClass src t span flags mods i declared = some v) :
    MemberShape v := by
  obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := resolveModifiedClass_some h
  cases kind <;> try contradiction
  all_goals cases fields; constructor

theorem resolveModifiedMember_shape (h : resolveModifiedMember src t span flags mods i = some v) :
    MemberShape v := by
  obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := resolveModifiedMember_some h
  cases kind <;> try contradiction
  all_goals cases fields; constructor

end seedbed_typescript.parser.full
