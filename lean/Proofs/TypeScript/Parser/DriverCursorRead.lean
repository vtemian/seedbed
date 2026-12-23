import Proofs.TypeScript.Parser.DriverTypeCursor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.cursor

open Spec.TypeScript

structure Read.Valid (src : Source) (pos : Nat) (s : full.Parser) (item : Read)
    (v : Full.Node) (stop : Nat) : Prop where
  end_eq : stop = item.stop.val
  node_rel : full.NodeRel src s item.node v item.node.span.stop.val
  lo : pos ≤ item.node.span.stop.val
  gap : item.node.span.stop.val ≤ item.stop.val
  bound : item.stop.val ≤ src.length

variable {src : Source} {pos p : Nat} {s out : full.Parser} {v : Full.Node} {x : dispatch.Value}
  {item : Read} {stop : Usize} {parsed : full.Parsed} {n : full.Node} {next : Step}

theorem Read.Valid.node (h : full.NodeRel src s parsed v p) (advance : pos ≤ p) :
    Read.Valid src pos s ⟨parsed, parsed.span.stop⟩ v p := by
  have limits := h.2.2.bounds
  rw [h.2.1] at limits
  exact ⟨h.1, ⟨rfl, h.2⟩, advance.trans h.1.le, Nat.le_refl _, limits.2⟩

theorem Read.Valid.grow (h : item.Valid src pos s v p) (more : full.Extends s out) :
    item.Valid src pos out v p :=
  ⟨h.end_eq, h.node_rel.grow more, h.lo, h.gap, h.bound⟩

theorem Read.Valid.weaken (h : item.Valid src pos s v p) {start : Nat} (le : start ≤ pos) :
    item.Valid src start s v p :=
  ⟨h.end_eq, h.node_rel, le.trans h.lo, h.gap, h.bound⟩

theorem unpack_spec (h : dispatch.CursorValue src pos s x v p) (advance : pos ≤ p) :
    ∃ item, unpack x = ok (some item) ∧ Read.Valid src pos s item v p := by
  rcases h with ⟨n, rfl, rel⟩ | ⟨⟨n, k, rfl, rel⟩, lo, gap, bound⟩
  · exact ⟨⟨n, n.span.stop⟩, rfl, Read.Valid.node rel advance⟩
  · have hs : v.span = specSpan n.span := rel.2.2.1
    have hc : p = k.val := rel.1
    rw [hs] at lo gap
    rw [hc] at gap bound
    exact ⟨⟨n, k⟩, rfl, hc, rel.2, lo, gap, bound⟩

theorem Read.Valid.done_spec (h : item.Valid src pos s v p) :
    done item ⦃ next => ∃ x, next = .Done (.Ok x) ∧ dispatch.CursorValue src pos s x v p ⦄ := by
  simp only [done]
  by_cases eq : item.node.span.stop = item.stop
  · simp only [ite_eq_left eq, WP.spec_ok]
    have stop_eq : p = item.node.span.stop.val := by rw [eq, h.end_eq]
    exact ⟨_, rfl, Or.inl ⟨_, rfl, stop_eq, h.node_rel.2⟩⟩
  · simp only [ite_eq_right eq, WP.spec_ok]
    refine ⟨_, rfl, Or.inr ⟨⟨item.node, item.stop, rfl, h.end_eq, h.node_rel⟩, ?_, ?_, ?_⟩⟩
    · rw [h.node_rel.2.1]
      exact h.lo
    · rw [h.node_rel.2.1, h.end_eq]
      exact h.gap
    · rw [h.end_eq]
      exact h.bound

def Published (src : Source) (pos : Nat) (s : full.Parser) (v : Full.Node) (stop : Nat)
    (next : Step) (out : full.Parser) : Prop :=
  full.Extends s out ∧ out.log = s.log ∧
    ((next = .Done (.Err (.Parse .TooLarge)) ∧ U32.max < out.nodes.val.length) ∨
      ∃ x, next = .Done (.Ok x) ∧ dispatch.CursorValue src pos out x v stop)

theorem carry_spec (h : driver.Published src s v p next out)
    (lo : pos ≤ p) (gap : p ≤ stop.val) (hi : stop.val ≤ src.length) :
    carry next stop ⦃ k => Published src pos s v stop.val k out ⦄ := by
  obtain ⟨ext, same, (⟨rfl, size⟩ | ⟨a, rfl, rel⟩)⟩ := h
  · rw [carry, WP.spec_ok]
    exact ⟨ext, same, Or.inl ⟨rfl, size⟩⟩
  have read : Read.Valid src pos out ⟨a, stop⟩ v stop.val :=
    ⟨rfl, ⟨rfl, rel.2⟩, lo.trans rel.1.le, rel.1.ge.trans gap, hi⟩
  rw [carry]
  apply WP.spec_mono read.done_spec
  exact fun _ result => ⟨ext, same, Or.inr result⟩

theorem publish_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val) n = some v)
    (span : v.span = specSpan n.span) (lo : pos ≤ n.span.stop.val)
    (gap : n.span.stop.val ≤ stop.val) (hi : stop.val ≤ src.length) :
    publish s n stop ⦃ k out => Published src pos s v stop.val k out ⦄ := by
  unfold publish
  apply WP.spec_bind (driver.publish_spec h h32 decode span)
  rintro ⟨next, out⟩ ok
  apply WP.spec_bind (carry_spec ok lo gap hi)
  intro k result
  rw [WP.spec_ok]
  exact result

end seedbed_typescript.parser.driver.cursor
