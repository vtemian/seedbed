import Proofs.TypeScript.Parser.FullRecord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

def Published (src : Source) (s : full.Parser) (v : Full.Node) (stop : Nat)
    (next : Step) (out : full.Parser) : Prop :=
  full.Extends s out ∧ out.log = s.log ∧
    ((next = .Done (.Err (.Parse .TooLarge)) ∧ U32.max < out.nodes.val.length) ∨
      ∃ p, next = .Done (.Ok (.Node p)) ∧ full.NodeRel src out p v stop)

variable {src : Source} {s : full.Parser} {v : Full.Node} {n : full.Node}
  {p : full.Parsed} {stop : Nat}

theorem push_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val) n = some v)
    (span : v.span = specSpan n.span) :
    full.Parser.push s n ⦃ r out => full.Extends s out ∧ out.log = s.log ∧
      ((r = .Err .TooLarge ∧ U32.max < out.nodes.val.length) ∨
        ∃ item, r = .Ok item ∧ full.NodeRel src out item v n.span.stop.val) ⦄ := by
  apply WP.spec_mono (full.Parser.push_spec s n h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, size⟩ | ⟨id, rfl, hi, _, hm, ht, hn⟩)
  · exact ⟨.refl h, rfl, Or.inl ⟨rfl, size⟩⟩
  · refine ⟨⟨hm, ht ▸ h, ?_, by simp [ht]⟩, ht, Or.inr ⟨_, rfl, rfl, span, ?_⟩⟩
    · rw [hn]
      exact List.prefix_append ..
    · rw [full.Means, hn, full.resolve_push src _ hi]
      exact decode

theorem publish_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val) n = some v)
    (span : v.span = specSpan n.span) :
    publish s n ⦃ next out => Published src s v n.span.stop.val next out ⦄ := by
  unfold publish
  apply WP.spec_bind (push_spec h h32 decode span)
  rintro ⟨r, out⟩ ⟨ext, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · simp [failed]
    exact ⟨ext, log, Or.inl ⟨rfl, size⟩⟩
  · simp
    exact ⟨ext, log, Or.inr ⟨item, rfl, rel⟩⟩

end seedbed_typescript.parser.driver
