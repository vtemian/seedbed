import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.ModuleIndicator
import Spec.TypeScript.Full.PragmaFile
import Spec.TypeScript.Full.SourceFile

namespace Spec.TypeScript.Full

structure FileBody where
  rule : Rule
  run : Source → Option (Alternative rule)
  samples : List String
  valid : samples.map (fun s => run (Initial.ascii s)) = rule.choices.map some

private def singlePragma (src : Source) : Option Pragma :=
  match filePragmas src with
  | [p] => some p
  | _ => none

private def pragmaLabel (src : Source) : Option (Alternative .pragma) := do
  match (← singlePragma src).name with
  | .reference => return ⟨"reference", by decide⟩
  | .amdModule => return ⟨"amd_module", by decide⟩
  | .amdDependency => return ⟨"amd_dependency", by decide⟩

private def referenceLabel (src : Source) : Option (Alternative .reference_directive) := do
  let .reference _ value ← singlePragma src | none
  match value with
  | .noDefaultLib => return ⟨"no_default_lib", by decide⟩
  | .types .. => return ⟨"types", by decide⟩
  | .lib .. => return ⟨"lib", by decide⟩
  | .path .. => return ⟨"path", by decide⟩
  | .invalid => return ⟨"invalid", by decide⟩

private def amdLabel (src : Source) : Option (Alternative .amd_directive) := do
  let .amd _ value ← singlePragma src | none
  match value with
  | .moduleName _ => return ⟨"module", by decide⟩
  | .dependency .. => return ⟨"dependency", by decide⟩

private def indicatorLabel (src : Source) : Option (Alternative .external_module_indicator) := do
  let .hit items stop _ := Initial.run grammar src 70 .statement_list (.root .ts) 0 | none
  guard (stop == src.length)
  match fileModuleIndicator src items.values with
  | none => return ⟨"script", by decide⟩
  | some node =>
    if node.explicitModule then return ⟨"explicit", by decide⟩
    guard (node.isImportMeta src)
    return ⟨"import_meta", by decide⟩

private def reparseLabel (src : Source) : Option (Alternative .reparse_module) := do
  let .ok file := parseFile src .ts | none
  guard (needsReparse file.first)
  let step ← file.selected.items.head?
  match step.pass with
  | .first => return ⟨"retain", by decide⟩
  | .reparse => return ⟨"replace", by decide⟩

private def fileLabel (src : Source) : Option (Alternative .source_file) := do
  let .ok file := parseFile src .ts | none
  if needsReparse file.first then return ⟨"reparsed", by decide⟩
  return ⟨"single", by decide⟩

private def amdModule := "/// <amd-module name='a'/>"
private def amdDependency := "/// <amd-dependency path='b'/>"

def fileBodies : List FileBody :=
  [⟨.pragma, pragmaLabel,
      ["/// <reference />", amdModule, amdDependency], by decide +kernel⟩,
   ⟨.reference_directive, referenceLabel,
      ["/// <reference no-default-lib='true'/>", "/// <reference types='a'/>",
       "/// <reference lib='b'/>", "/// <reference path='c'/>", "/// <reference />"],
      by decide +kernel⟩,
   ⟨.amd_directive, amdLabel, [amdModule, amdDependency], by decide +kernel⟩,
   ⟨.external_module_indicator, indicatorLabel,
      ["export {};", "import.meta;", "import('a');"], by decide +kernel⟩,
   ⟨.reparse_module, reparseLabel,
      ["x;await(x);export {};", "await(x);export {};"], by decide +kernel⟩,
   ⟨.source_file, fileLabel, ["await(x);", "await(x);export {};"], by decide +kernel⟩]

def fileAlternatives : List (Rule × String) :=
  fileBodies.flatMap fun b => b.rule.choices.map fun a => (b.rule, a.val)

theorem fileAlternatives_unique : fileAlternatives.Nodup := by decide +kernel

end Spec.TypeScript.Full
