import Proofs.CSS.Comment
import Proofs.CSS.Ident
import Proofs.CSS.Prefixed
import Spec.CSS.Scan
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem specialToken_advances {src : Source} {p c : Nat} {t : Token}
    (hit : specialToken src p c = some t) : t.Advances src.length p := by
  unfold specialToken at hit
  split_ifs at hit
  · exact commentToken_advances hit
  · exact stringToken_advances hit
  · exact prefixedToken_advances hit
  · exact markerToken_advances hit

theorem scan_advances {src : Source} {p : Nat} (live : p < src.length) :
    (scan src p).Advances src.length p := by
  simp only [scan]
  split
  next t hit => exact specialToken_advances hit
  split
  next t hit =>
    split at hit
    · exact numericToken_advances hit
    · contradiction
  cases h : identLike src p with
  | some t => exact identLike_advances h
  | none => exact fallbackToken_advances live

theorem scan_eof {src : Source} {p : Nat} (done : src.length ≤ p) :
    scan src p = eof src.length := by
  have miss : startsIdentifier src p = false :=
    Bool.eq_false_iff.mpr (fun h => Nat.not_lt_of_ge done (startsIdentifier_live h))
  rw [scan, peek_end done, fallbackToken_eof done, identLike, miss]
  rfl

theorem scan_eof_iff {src : Source} {p : Nat} :
    (scan src p).kind = .eof ↔ src.length ≤ p := by
  refine ⟨fun h => Nat.le_of_not_gt (fun lt => (scan_advances lt).2.2.2 h), ?_⟩
  intro done
  rw [scan_eof done]
  rfl

theorem tokenization_unique (src : Source) : ∃! ts, Tokenization src ts := by
  obtain ⟨ts, h⟩ := Trace.total (size := src.length) (scan := scan src)
    (fun _ => scan_advances) (Nat.zero_le _)
  exact ⟨ts, h, fun _ h' => Trace.unique h' h⟩

end Spec.CSS

namespace seedbed_css.scan

@[step]
theorem special_token_spec (src : Slice U8) (p : Usize) (c : U32) :
    special_token src p c ⦃ r => r.map specToken =
      Spec.CSS.specialToken (specSource src) p.val c.val ⦄ := by
  unfold special_token Spec.CSS.specialToken
  simp only [u32_eq_iff]
  split
  next h =>
    rw [ite_eq_left (show c.val = 47 from h)]
    exact comment.comment_token_spec src p
  next h =>
    rw [ite_eq_right (show c.val ≠ 47 from h)]
    step as ⟨b, hb⟩
    rw [← hb]
    split
    · exact quoted.string_token_spec src p
    simp only [Bool.or_eq_true, beq_iff_eq]
    split_ifs
    all_goals first
      | exact prefixed.prefixed_token_spec src p
      | exact marker.marker_token_spec src p
      | simp_all

@[step]
theorem numeric_lead_spec (c : U32) : numeric_lead c ⦃ r => r = Spec.CSS.numericLead c.val ⦄ := by
  unfold numeric_lead Spec.CSS.numericLead
  simp only [u32_eq_iff]
  split_ifs
  all_goals try step as ⟨b, hb⟩
  all_goals simp_all

@[step]
theorem scan_spec (src : Slice U8) (p : Usize) :
    scan src p ⦃ r => specToken r = Spec.CSS.scan (specSource src) p.val ⦄ := by
  unfold scan Spec.CSS.scan
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  simp only [← hs, specScalar, ← ho]
  cases o with
  | some t => simp
  | none =>
    step as ⟨b, hb⟩
    simp only [Option.map_none, ← hb]
    split
    · step as ⟨n, hn⟩
      rw [← hn]
      cases n with
      | some t => simp
      | none =>
        step as ⟨a, ha⟩
        rw [← ha]
        cases a
        · exact token.fallback_token_spec src p
        · simp
    · step as ⟨a, ha⟩
      rw [← ha]
      cases a
      · exact token.fallback_token_spec src p
      · simp

theorem scan_outcome (src : Slice U8) (p : Usize) :
    scan src p ⦃ r =>
      if p.val < src.length then (specToken r).Advances src.length p.val
      else specToken r = Spec.CSS.eof src.length ⦄ := by
  apply WP.spec_mono (scan_spec src p)
  intro r hr
  rw [hr, ← specSource_length]
  split
  next live => exact Spec.CSS.scan_advances live
  next done => exact Spec.CSS.scan_eof (Nat.le_of_not_gt done)

end seedbed_css.scan
