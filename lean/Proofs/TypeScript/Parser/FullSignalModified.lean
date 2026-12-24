import Proofs.TypeScript.Parser.FullSignalFamily
import Spec.TypeScript.Full.FileModified
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem view_member (out : full.Table) (mods : Flow) (r : Row) :
    (addMember mods r).view out = withModifiers (mods.view out) (r.view out) := by
  simp only [addMember, Row.view, Flow.view, view_first, withModifiers, file_hints.Hints.view_combine]

private theorem view_declaration (out : full.Table) (r : Row) (decl exported : Bool) :
    (addDecl r decl exported).view out = withDeclaration (r.view out) decl exported := by
  cases r with | mk _ _ label _ _ _ _ => cases label <;> cases decl <;> rfl

theorem inspect_modified {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .modified) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, module_row, get_eq, at_items, modified_eq, member_eq, Std.bind_ok,
        WP.spec_ok]
    case ModifiedTypeMember =>
      obtain ⟨ms, n, hm, hi, bare, _, rfl⟩ := resolveModifiedMember_some hd
      rw [view_member, h.items hm, h _ _ hi, inspect_member _ ms bare]
    case ModifiedClassMember =>
      obtain ⟨ms, n, hm, hi, bare, _, rfl⟩ := resolveModifiedClass_some hd
      have safe := resolveModifiedClass_safe hd hm
      rw [view_member, h.items hm, h _ _ hi, inspect_class _ ms safe bare]
    case ModifiedDeclaration =>
      obtain ⟨ms, n, hm, hi, bare, _, rfl⟩ := resolveModifiedDeclaration_some hd
      have safe := resolveModifiedDeclaration_safe hd hm
      rw [view_declaration, view_member, h.items hm, h _ _ hi, h.has hm, h.has hm,
        Full.FileSignal.inspect_modified _ ms _ safe bare]
      rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
