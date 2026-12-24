import Proofs.TypeScript.Parser.Attempt
import Proofs.TypeScript.Parser.ParameterList
import Proofs.TypeScript.Parser.TypeParameters

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

variable {src : Source} {s t : Parser} {d : parser.Delimited} {v : Initial.Delimited}

theorem ListRel.grow (h : ListRel src s d v) (ha : s.arena.nodes.val <+: t.arena.nodes.val) :
    ListRel src t d v :=
  ⟨h.1, ItemsRel.grow h.2 ha⟩

theorem ListRel.trailing (h : ListRel src s d v) :
    v.items.trailingComma = d.items.trailing_comma := by
  have hd := h.2
  unfold decodeItems at hd
  split at hd
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hd
    rw [← he]
  · contradiction

def OptionalItemsRel (src : Source) (out : Parser) (ids : Option tree.Items)
    (value : Option Initial.Delimited) : Prop :=
  ids.mapM (decodeItems src (decode src out.arena.nodes.val)) =
    some (value.map Initial.Delimited.items)

theorem OptionalItemsRel.grow {ids : Option tree.Items} {value : Option Initial.Delimited}
    (h : OptionalItemsRel src s ids value) (ha : s.arena.nodes.val <+: t.arena.nodes.val) :
    OptionalItemsRel src t ids value := by
  unfold OptionalItemsRel at h ⊢
  cases ids with
  | none => exact h
  | some items =>
    cases he : decodeItems src (decode src s.arena.nodes.val) items with
    | none => simp [he] at h
    | some vs =>
      have hg := ItemsRel.grow (s := s) (t := t) he ha
      unfold ItemsRel at hg
      simpa only [Option.mapM_some, he, hg] using h

namespace head

def ArrowRel (src : Source) (out : Parser) (p : ArrowHead)
    (v : Initial.Delimited × Initial.Delimited × Token) : Prop :=
  ListRel src out p.types v.1 ∧ ListRel src out p.params v.2.1 ∧
    v.2.2.span = specSpan p.arrow

def CallRel (src : Source) (out : Parser) (p : CallHead)
    (v : Option Initial.Delimited × Token) : Prop :=
  OptionalItemsRel src out p.types v.1 ∧ v.2.span = specSpan p.left

end head

end seedbed_typescript.parser
