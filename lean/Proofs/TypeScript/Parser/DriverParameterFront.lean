import Proofs.TypeScript.Parser.DriverGroupsJoin
import Proofs.TypeScript.Parser.NameRole
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.FormalModifiersRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter

open Spec.TypeScript

def Front.Valid (src : Source) (s t : full.Parser) (front : Front)
    (mods : Option (Initial.Items Full.Node)) (pos : Nat) : Prop :=
  front.saved = s.log.live ∧
  full.resolveOptionalItems src (full.decode src t.nodes.val) front.mods = some mods ∧
  ∀ v, mods = some v →
    v.values.head?.map (·.span.start) = some front.first.val ∧ front.first.val ≤ pos

theorem Front.Valid.grow {src : Source} {s t u : full.Parser} {front : Front}
    {mods : Option (Initial.Items Full.Node)} {pos : Nat}
    (h : Front.Valid src s t front mods pos) (hp : t.nodes.val <+: u.nodes.val) :
    Front.Valid src s u front mods pos := by
  refine ⟨h.1, ?_, h.2.2⟩
  have resolved := h.2.1
  cases eq : front.mods with
  | none =>
    rw [eq] at resolved
    exact resolved
  | some items =>
    rw [eq, full.resolveOptionalItems] at resolved
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp resolved
    have rel : full.ItemsRel src t items v items.span.stop.val := ⟨rfl, hv⟩
    rw [full.resolveOptionalItems, (rel.grow hp).2]
    rfl

theorem start_byte_spec {src : Source} {t : full.Parser} {items : full.Items}
    {v : Initial.Items Full.Node} {p : Nat}
    (rel : full.ItemsRel src t items v items.span.stop.val)
    (hd : v.values.head?.map (·.span.start) = some p) :
    start_byte t items ⦃ k => k.val = p ⦄ := by
  have same : t.nodes.val.take t.nodes.len.val = t.nodes.val := by
    change t.nodes.val.take t.nodes.val.length = t.nodes.val
    rw [List.take_length]
  obtain ⟨_, _, len, child⟩ := full.resolveItems_children (s := t) (parent := t.nodes.len)
    (items := items) (src := src) (v := v) (by rw [same]; exact rel.2)
  rw [List.head?_eq_getElem?] at hd
  obtain ⟨first, hh, hp⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨hv, _⟩ := List.getElem?_eq_some_iff.mp hh
  have hi : 0 < items.values.val.length := by rw [len]; exact hv
  obtain ⟨_, he, _, means⟩ := child 0 _ (List.getElem?_eq_getElem hi)
  rw [hh] at he
  cases he
  obtain ⟨node, found, decode⟩ := means.lookup
  unfold start_byte
  step as ⟨id, index⟩
  rw [index]
  apply WP.spec_bind (full.Parser.node_spec t _)
  intro x hx
  rw [hx, found]
  simp only [WP.spec_ok]
  rw [← hp, full.decodeNode_span decode]
  rfl

private theorem or_result (a b : Bool) : (if a then ok true else ok b) = ok (a || b) := by
  cases a <;> rfl

theorem lead_eq (ctx : Initial.Context) (k : token.TokenKind) :
    lead (full.project ctx) k = ok (Full.formalLead ctx (specTokenKind k)) := by
  obtain ⟨_, role, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
  simp only [lead, role, kind_eq, Std.bind_ok, or_result, Full.formalLead,
    Bool.beq_eq_decide_eq, Bool.or_assoc] <;> rfl

end seedbed_typescript.parser.driver.parameter
