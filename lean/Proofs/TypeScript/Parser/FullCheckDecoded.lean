import Proofs.TypeScript.Parser.FullCheckPlan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

structure Decoded (src : Source) (x : SourceFile) (i : NodeId) (raw : Node) (v : Full.Node) :
    Prop where
  look : x.parser.nodes.val[i.val]? = some raw
  result : decodeNode src (decode src (x.parser.nodes.val.take i.val)) raw = some v

theorem decoded (means : Means src x.parser i v) (look : x.parser.nodes.val[i.val]? = some raw) :
    Decoded src x i raw v := by
  obtain ⟨entry, found, result⟩ := means.lookup
  cases Option.some.inj (look.symm.trans found)
  exact ⟨look, result⟩

theorem Decoded.bounds (d : Decoded src x i raw v) :
    raw.span.start.val ≤ raw.span.stop.val ∧ raw.span.stop.val ≤ src.length := by
  have result := d.result
  unfold decodeNode at result
  split at result
  · assumption
  · contradiction

end seedbed_typescript.parser.full.check_view
