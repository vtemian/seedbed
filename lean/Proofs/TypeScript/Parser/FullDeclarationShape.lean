import Proofs.TypeScript.Parser.FullMeaning
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.full

open Spec.TypeScript

inductive DeclarationShape : Full.Node → Prop where
  | classDeclaration {span fields flags} : DeclarationShape (.mk span .classDeclaration fields flags)
  | functionDeclaration {span fields flags} : DeclarationShape (.mk span .functionDeclaration fields flags)
  | variableStatement {span fields flags} : DeclarationShape (.mk span .variableStatement fields flags)
  | typeAliasDeclaration {span fields flags} : DeclarationShape (.mk span .typeAliasDeclaration fields flags)
  | interfaceDeclaration {span fields flags} : DeclarationShape (.mk span .interfaceDeclaration fields flags)
  | enumDeclaration {span fields flags} : DeclarationShape (.mk span .enumDeclaration fields flags)
  | moduleDeclaration {span fields flags} : DeclarationShape (.mk span .moduleDeclaration fields flags)
  | importEqualsDeclaration {span fields flags} : DeclarationShape (.mk span .importEqualsDeclaration fields flags)
  | importDeclaration {span fields flags} : DeclarationShape (.mk span .importDeclaration fields flags)
  | exportDeclaration {span fields flags} : DeclarationShape (.mk span .exportDeclaration fields flags)
  | exportAssignment {span fields flags} : DeclarationShape (.mk span .exportAssignment fields flags)
  | namespaceExportDeclaration {span fields flags} : DeclarationShape (.mk span .namespaceExportDeclaration fields flags)

variable {src : Source} {t : Table} {span : Span} {amb : Bool}
  {mods : Items} {i : NodeId} {v : Full.Node}

theorem resolveModifiedDeclaration_shape (h : resolveModifiedDeclaration src t span mods i amb = some v) :
    DeclarationShape v := by
  obtain ⟨_, ⟨_, kind, fields, _⟩, _, _, bare, _, rfl⟩ := resolveModifiedDeclaration_some h
  cases kind <;> try contradiction
  all_goals cases fields; constructor

end seedbed_typescript.parser.full
