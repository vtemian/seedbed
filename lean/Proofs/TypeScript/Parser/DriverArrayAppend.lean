import Proofs.TypeScript.Parser.DriverList
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array_binding

open Spec.TypeScript
open list (Head child)

theorem element_eq (head : Head) :
    element head = ok (.Call (.Node .BindingElement) (child head) (.Bindings (.ArrayBinding head))) := rfl

def Owner.request (owner : Owner) (head : Head) : Step :=
  match owner with
  | .Binding => .Call (.Node .BindingElement) (child head) (.Bindings (.ArrayBinding head))
  | .Elements => .Call (.Node .ArrayElement)
      ⟨head.items.span.stop, head.depth, head.context⟩ (.ArrayElements head)

theorem next_eq (head : Head) : array.next head = ok (Owner.Elements.request head) := rfl

theorem append_spec (src : Slice U8) (s : full.Parser) (head : Head) (item : full.Parsed)
    (stop : Usize) (trailing : Bool) (owner : Owner) {v : Initial.Items Full.Node} {value : Full.Node}
    (h : head.Valid (specSource src) s v) (means : full.Means (specSource src) s item.id value)
    (lt : head.items.span.stop.val < stop.val) (hi : stop.val ≤ (specSource src).length) :
    append head item stop trailing owner ⦃ step => ∃ next : Head,
      step = owner.request next ∧
      next.saved = head.saved ∧ next.start = head.start ∧ next.depth = head.depth ∧
      next.context = head.context ∧
      next.Valid (specSource src) s ⟨⟨v.span.start, stop.val⟩, v.values ++ [value], trailing⟩ ⦄ := by
  unfold append
  apply WP.spec_bind (list.append_spec src s head item stop trailing h means lt hi)
  rintro next ⟨saved, start, depth, context, _, valid⟩
  cases owner <;> simp only [element_eq, next_eq, WP.spec_ok] <;>
    exact ⟨next, rfl, saved, start, depth, context, valid⟩

end seedbed_typescript.parser.driver.array_binding
