import Proofs.TypeScript.Parser.Post
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def ListRel (src : Source) (out : Parser) (d : parser.Delimited) (value : Initial.Delimited) : Prop :=
  value.span = specSpan d.span ∧
    decodeItems src (decode src out.arena.nodes.val) d.items = some value.items

abbrev DelimitedPost (src : Source) (closed : Bool) (s : Parser) (r : Outcome parser.Delimited)
    (out : Parser) (answer : Reply Initial.Delimited) : Prop :=
  Post closed (fun p => p.span.stop.val) (ListRel src) s r out answer

theorem Delimited.single_spec (src : Source) {t : Parser} (left right : text.Span) (stop : Usize)
    {id : tree.NodeId} {value : Initial.Node} (trailing : Bool) (hp : Means src t.arena id value)
    (hlo : left.stop.val ≤ stop.val) (hhi : stop.val ≤ src.length) :
    Delimited.single left right stop id trailing ⦃ v =>
      ListRel src t v ⟨⟨left.start.val, right.stop.val⟩,
        ⟨⟨left.stop.val, stop.val⟩, [value], trailing⟩⟩ ∧ v.span.stop = right.stop ⦄ := by
  unfold Delimited.single
  step as ⟨values, hv⟩
  unfold Means at hp
  simp [ListRel, decodeItems, specSpan, hv, hlo, hhi, hp]

end seedbed_typescript.parser
