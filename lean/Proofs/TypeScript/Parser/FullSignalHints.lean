import Proofs.TypeScript.Parser.FullSignalAppend
import Proofs.TypeScript.Parser.FullHintValue
import Spec.TypeScript.Full.HintProbe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript

theorem hints_spec {src : Source} {s : Parser} {t : Table} {i : NodeId} {v : Full.Node}
    (seen : Scanned src s t) (node : Means src s i v) (mode : token.Mode) :
    t.hints i mode ⦃ r => r.view = Full.directHints src (specMode mode) v ⦄ := by
  have found := seen i v node
  rw [Table.hints, get_eq, Std.bind_ok]
  cases mode with
  | Ts =>
    erw [WP.spec_ok]
    exact congrArg (fun r : ReadRow => r.tree.ts) found
  | Tsx =>
    erw [WP.spec_ok]
    exact congrArg (fun r : ReadRow => r.tree.tsx) found

end seedbed_typescript.parser.full.file_module
