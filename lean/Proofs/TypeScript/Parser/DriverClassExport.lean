import Proofs.TypeScript.Parser.DriverGroupsStatic
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

theorem exported_spec {src : Source} {t : full.Parser} {a : full.Items}
    {v : Initial.Items Full.Node} (rel : full.ItemsRel src t a v a.span.stop.val) :
    exported t a = ok (Full.exportModifier v) := by
  simp only [exported, groups_static.any_spec .Export rel, groups_static.any_spec .Default rel,
    groups_static.findKeyword_eq,
    groups_static.Query.kind, Std.bind_ok, Full.exportModifier]
  split <;> rfl

end seedbed_typescript.parser.driver.class_definition
