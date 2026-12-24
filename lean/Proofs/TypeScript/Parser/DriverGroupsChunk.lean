import Proofs.TypeScript.Parser.DriverGroupsJoin
import Proofs.TypeScript.Parser.DriverGroupsStatic
import Proofs.TypeScript.Parser.FullModifierList
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.ModifierGroupRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups

open Spec.TypeScript

structure Chunk (src : Source) (s : full.Parser) (items : full.Items)
    (start : Nat) (values : List Full.Node) : Prop where
  rel : full.ItemsRel src s items ⟨⟨start, items.span.stop.val⟩, values, false⟩ items.span.stop.val
  len : values.length ≤ items.span.stop.val

variable {src : Source} {s t : full.Parser} {a b : full.Items} {start : Nat}
  {xs : List Full.Node} {v : Initial.Items Full.Node} {ctx : Initial.Context}
  {d pos : Nat} {tr : Initial.Derivation}

theorem Chunk.grow (h : Chunk src s a start xs) (more : full.Extends s t) :
    Chunk src t a start xs := ⟨h.rel.grow more.2.2.1, h.len⟩

theorem Chunk.start_eq (h : Chunk src s a start xs) :
    a.span.start.val = start := (congrArg Span.start h.rel.span).symm

theorem Chunk.plain (h : Chunk src s a start xs) : a.trailing_comma = false := by
  have res := h.rel.2
  rw [full.resolveItems, ite_eq_left h.rel.bounds] at res
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp res
  exact congrArg Initial.Items.trailingComma he

theorem Chunk.join (left : Chunk src s a start xs)
    (right : full.ItemsRel src s b v b.span.stop.val)
    (room : v.values.length + a.span.stop.val ≤ b.span.stop.val) :
    groups_join.join a b ⦃ out =>
      out.span.stop = b.span.stop ∧ Chunk src s out start (xs ++ v.values) ⦄ := by
  have order := (Nat.le_add_left a.span.stop.val v.values.length).trans room
  apply WP.spec_mono (groups_join.join_spec left.rel right left.len room order)
  intro out ho
  have eq : out.span.stop = b.span.stop := UScalar.eq_of_val_eq ho.1.symm
  refine ⟨eq, ⟨?_, ?_⟩⟩
  · rw [eq]
    rw [right.span] at ho
    exact ho
  · rw [eq, List.length_append, Nat.add_comm]
    exact (Nat.add_le_add_left left.len _).trans room

theorem keyword_bounds {src : Full.Read.Input}
    (hit : Full.Read.run Full.grammar src d .modifier_list ctx pos = .hit v a.span.stop.val tr)
    (rel : full.ItemsRel src s a v a.span.stop.val) :
    Chunk src s a pos v.values ∧ v.values.length + pos ≤ a.span.stop.val := by
  have done := (Full.incremental_modifier_list (extra := Full.driverRules)
    (src := src) (ctx := ctx) (pos := pos) d).trans hit
  obtain ⟨span, plain, _, len, _⟩ := Full.incremental_modifier_list_bounds done
  refine ⟨⟨?_, (Nat.le_add_right _ _).trans len⟩, len⟩
  rw [← span, ← plain]
  exact rel

theorem decorator_bounds {src : Full.Read.Input}
    (hit : Full.Read.run (Full.incremental Full.driverRules) src d .decorator_list ctx pos =
      .hit v a.span.stop.val tr) (rel : full.ItemsRel src s a v a.span.stop.val) :
    Chunk src s a pos v.values ∧ v.values.length + pos ≤ a.span.stop.val := by
  obtain ⟨span, plain, _, len, _⟩ := Full.incremental_decorator_list_bounds hit
  refine ⟨⟨?_, (Nat.le_add_right _ _).trans len⟩, len⟩
  rw [← span, ← plain]
  exact rel

end seedbed_typescript.parser.driver.groups
