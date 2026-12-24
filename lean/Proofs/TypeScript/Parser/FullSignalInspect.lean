import Proofs.TypeScript.Parser.FullSignalLeaf
import Proofs.TypeScript.Parser.FullSignalPlain
import Proofs.TypeScript.Parser.FullSignalTyped
import Proofs.TypeScript.Parser.FullSignalUnusual
import Proofs.TypeScript.Parser.FullSignalStatement
import Proofs.TypeScript.Parser.FullSignalFunction
import Proofs.TypeScript.Parser.FullSignalCall
import Proofs.TypeScript.Parser.FullSignalBinding
import Proofs.TypeScript.Parser.FullSignalModified
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

theorem inspect_total : InspectTotal := by
  intro src t id n
  obtain ⟨span, ctx, kind⟩ := n
  cases kind <;>
      simp only [inspect, module_alias, module_reference] <;>
      simp only [binding_single, binding_param,
        binding_this, binding_doc, binding_modified, module_row, function_row, function_tail, method_tail,
        typed_children, signature, parts, get_eq, at_optional_items, at_optional_body, at_optional_name, at_optional,
        at_name, at_body, at_child, at_items, access_eq, identifier_eq, token_eq, meta_property_eq,
        modified_eq, member_eq, imported_eq, empty_eq, join_eq, ordinary_eq, direct_eq, declaration_eq,
        blocked_eq, declared_eq, boundary_eq, method_eq, Std.bind_ok, WP.spec_ok]

theorem inspect_spec : InspectSpec := by
  intro src t out table id n v h hd self
  cases group : family n.kind with
  | leaf => exact inspect_leaf h hd group
  | plain => exact inspect_plain h hd group
  | typed => exact inspect_typed h hd group
  | unusual => exact inspect_unusual h hd self group
  | statement => exact inspect_statement h hd group
  | function => exact inspect_function h hd group
  | call => exact inspect_call h hd group
  | binding => exact inspect_binding h hd group
  | modified => exact inspect_modified h hd group

end seedbed_typescript.parser.full.file_module
