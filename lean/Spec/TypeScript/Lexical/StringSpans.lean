import Spec.TypeScript.Lexical.StringLiteralValid

namespace Spec.TypeScript

def stringUnitSpans (pos : Nat) : List StringUnit → List Span
  | [] => []
  | u :: us => ⟨pos, u.next⟩ :: stringUnitSpans u.next us

def StringLiteral.spans (s : StringLiteral) : List Span :=
  let start := s.span.start + 1
  ⟨s.span.start, start⟩ ::
    (stringUnitSpans start s.characters ++ [⟨s.span.stop - 1, s.span.stop⟩])

variable {src : Source} {pos stop : Nat} {quote : StringQuote} {us : List StringUnit}
  {s : StringLiteral}

theorem StringSteps.covers (h : StringSteps src quote pos stop us) (hb : stop ≤ src.length) :
    Covers src.length pos stop (stringUnitSpans pos us) := by
  induction h with
  | nil => exact ⟨rfl, hb⟩
  | cons hu _ ih => exact ⟨rfl, Nat.le_of_lt (stringCharacter_valid hu).1, ih hb⟩

theorem StringSteps.nonempty (h : StringSteps src quote pos stop us) :
    ∀ a ∈ stringUnitSpans pos us, a.start < a.stop := by
  induction h with
  | nil => simp [stringUnitSpans]
  | cons hu _ ih =>
    exact List.forall_mem_cons.mpr ⟨(stringCharacter_valid hu).1, ih⟩

theorem stringLiteral_spans (h : stringLiteral src pos = .ok (some s)) :
    Covers src.length pos s.span.stop s.spans := by
  obtain ⟨start, last, hs, hv, he, hspan⟩ := stringLiteral_some.mp h
  have hw : start = pos + 1 := (matchBytes_bounds hs).1
  have hb := (matchBytes_bounds he).2 (by simp)
  subst start
  simp only [StringLiteral.spans, hspan, Nat.add_sub_cancel]
  refine ⟨rfl, Nat.le_succ _, ?_⟩
  exact (hv.covers (Nat.le_of_succ_le hb)).append ⟨rfl, Nat.le_succ _, rfl, hb⟩

theorem stringLiteral_spans_nonempty (h : stringLiteral src pos = .ok (some s)) :
    ∀ a ∈ s.spans, a.start < a.stop := by
  obtain ⟨start, last, hs, hv, _, hspan⟩ := stringLiteral_some.mp h
  have hw : start = pos + 1 := (matchBytes_bounds hs).1
  subst start
  simp only [StringLiteral.spans, hspan, Nat.add_sub_cancel, List.forall_mem_cons,
    List.forall_mem_append]
  exact ⟨Nat.lt_succ_self _, hv.nonempty, Nat.lt_succ_self _, by simp⟩

theorem stringLiteral_rebuild (h : stringLiteral src pos = .ok (some s)) :
    s.spans.flatMap (·.bytes src) ++ src.drop s.span.stop = src.drop pos :=
  (stringLiteral_spans h).rebuild

theorem stringLiteral_bytes (h : stringLiteral src pos = .ok (some s)) :
    s.spans.flatMap (·.bytes src) = s.span.bytes src := by
  apply List.append_cancel_right (bs := src.drop s.span.stop)
  rw [stringLiteral_rebuild h, Span.bytes, (stringLiteral_valid h).1]
  have hl := (stringLiteral_spans h).bounds.1
  have hd : (src.drop pos).drop (s.span.stop - pos) = src.drop s.span.stop := by
    rw [List.drop_drop, Nat.add_sub_of_le hl]
  rw [← hd, List.take_append_drop]

end Spec.TypeScript
