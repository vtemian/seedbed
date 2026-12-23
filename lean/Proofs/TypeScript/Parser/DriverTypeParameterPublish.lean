import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.Rules.TypeParameter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context}
  {modifiers : Option full.Items} {mods : Option (Initial.Items Full.Node)}
  {identifier : full.NodeId} {ident : Full.Node} {expr : Option full.NodeId}
  {start stop : Usize}

theorem optional_items_grow
    (hm : full.resolveOptionalItems src (full.decode src s.nodes.val) modifiers = some mods)
    (hp : s.nodes.val <+: t.nodes.val) :
    full.resolveOptionalItems src (full.decode src t.nodes.val) modifiers = some mods := by
  cases modifiers with
  | none => exact hm
  | some items =>
    rw [full.resolveOptionalItems] at hm ⊢
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm
    have rel : full.ItemsRel src s items v items.span.stop.val := ⟨rfl, hv⟩
    rw [(rel.grow hp).2]
    rfl

theorem first_spec {first : Usize} {p : full.Parsed} {next : Nat}
    (hm : full.resolveOptionalItems src (full.decode src s.nodes.val) modifiers = some mods)
    (hn : full.NodeRel src s p ident next)
    (head : ∀ v, mods = some v → v.values.head?.map (·.span.start) = some first.val) :
    ((mods.bind (·.values.head?)).getD ident).span.start =
      (if modifiers.isSome then first else p.span.start).val := by
  cases modifiers with
  | none =>
    rw [full.resolveOptionalItems] at hm
    cases hm
    exact congrArg Span.start hn.2.1
  | some items =>
    rw [full.resolveOptionalItems] at hm
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨node, eq, pos⟩ := Option.map_eq_some_iff.mp (head v rfl)
    change (v.values.head?.getD ident).span.start = first.val
    rw [eq]
    exact pos

theorem publish_fields_spec {constraintId defaultId : Option full.NodeId}
    {bound : Option (Sum Full.Node Full.Node)} {fallback : Option Full.Node}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hm : full.resolveOptionalItems src (full.decode src s.nodes.val) modifiers = some mods)
    (hn : full.Means src s identifier ident)
    (hc : full.resolveOptional (full.decode src s.nodes.val) constraintId = some (bound.bind Sum.getLeft?))
    (hd : full.resolveOptional (full.decode src s.nodes.val) defaultId = some fallback)
    (he : full.resolveOptional (full.decode src s.nodes.val) expr = some (bound.bind Sum.getRight?))
    (first : ((mods.bind (·.values.head?)).getD ident).span.start = start.val)
    (lo : start.val ≤ stop.val) (hi : stop.val ≤ src.length) :
    publish s ⟨⟨start, stop⟩, full.project ctx,
      .TypeParameter modifiers identifier constraintId defaultId expr⟩
      ⦃ next out => Published src s (Full.Node.typeParam ctx mods ident bound fallback stop.val)
        stop.val next out ⦄ := by
  let node : full.Node := ⟨⟨start, stop⟩, full.project ctx,
    .TypeParameter modifiers identifier constraintId defaultId expr⟩
  have decode : full.decodeNode src (full.decode src s.nodes.val) node =
      some (Full.Node.typeParam ctx mods ident bound fallback stop.val) := by
    unfold full.Means at hn
    rw [full.decodeNode, ite_eq_left (And.intro lo hi)]
    simp only [node, full.resolveTypeParameter, hm, hn, hc, hd, he, Full.Node.typeParam, first]
    rfl
  exact driver.publish_spec h h32 decode (congrArg (fun p => (⟨p, stop.val⟩ : Span)) first)

theorem publish_type_parameter_spec {expression : Option Full.Node}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hm : full.resolveOptionalItems src (full.decode src s.nodes.val) modifiers = some mods)
    (hn : full.Means src s identifier ident)
    (he : full.resolveOptional (full.decode src s.nodes.val) expr = some expression)
    (first : ((mods.bind (·.values.head?)).getD ident).span.start = start.val)
    (lo : start.val ≤ stop.val) (hi : stop.val ≤ src.length) :
    publish s ⟨⟨start, stop⟩, full.project ctx, .TypeParameter modifiers identifier none none expr⟩
      ⦃ next out => Published src s
        (Full.Node.typeParam ctx mods ident (expression.map Sum.inr) none stop.val) stop.val next out ⦄ := by
  refine publish_fields_spec (ctx := ctx) (constraintId := none) (defaultId := none)
    (expr := expr) (bound := expression.map Sum.inr) (fallback := none)
    h h32 hm hn ?_ rfl ?_ first lo hi
  · cases expression <;> rfl
  · cases expression <;> exact he

end seedbed_typescript.parser.driver.type_parameter
