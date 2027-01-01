import Proofs.CSS.Scan
import Spec.CSS.Tokenize
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem tokensFrom_step {src : Source} {p : Nat} (h : p < src.length) :
    tokensFrom src p = scan src p :: tokensFrom src (scan src p).stop := by
  rw [tokensFrom, dite_eq_left ⟨h, (scan_advances h).2.1⟩]

theorem tokensFrom_end {src : Source} {p : Nat} (h : src.length ≤ p) :
    tokensFrom src p = [eof src.length] := by
  rw [tokensFrom, dite_eq_right (fun k => Nat.not_lt_of_ge h k.1)]

theorem tokensFrom_trace {src : Source} {p : Nat} (h : p ≤ src.length) :
    Trace src.length (scan src) p (tokensFrom src p) := by
  rcases Nat.eq_or_lt_of_le h with rfl | live
  · rw [tokensFrom_end (Nat.le_refl _)]
    exact .done
  · have step := scan_advances live
    rw [tokensFrom_step live]
    exact .step rfl step (tokensFrom_trace step.2.2.1)
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left live step.2.1

theorem tokenize_trace (src : Source) : Tokenization src (tokenize src) :=
  tokensFrom_trace (Nat.zero_le _)

theorem tokenize_exact (src : Source) (ts : List Token) : tokenize src = ts ↔ Tokenization src ts :=
  (tokenize_trace src).exact_iff

namespace Trace

variable {size p : Nat} {next : Nat → Token} {ts : List Token}

theorem start_le (h : Trace size next p ts) {t : Token} (mem : t ∈ ts) : p ≤ t.start := by
  induction h with
  | done =>
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_refl _
  | step _ ht _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ht.1.symm.le
    · exact Nat.le_trans ht.2.1.le (ih tail)

theorem ordered (h : Trace size next p ts) :
    ts.Pairwise (fun a b => a.start < b.start ∧ a.stop ≤ b.start) := by
  induction h with
  | done => simp
  | step _ ht rest ih =>
    refine List.pairwise_cons.mpr ⟨fun _ mem => ?_, ih⟩
    have le := rest.start_le mem
    exact ⟨ht.1.symm ▸ Nat.lt_of_lt_of_le ht.2.1 le, le⟩

theorem covers (h : Trace size next p ts) {i : Nat} (lo : p ≤ i) (hi : i < size) :
    ∃! t, t ∈ ts ∧ t.start ≤ i ∧ i < t.stop := by
  induction h with
  | done => exact False.elim (Nat.not_lt_of_ge lo hi)
  | @step p t ts _ ht rest ih =>
    rcases Nat.lt_or_ge i t.stop with inside | after
    · refine ⟨t, ⟨List.mem_cons_self, ht.1.symm ▸ lo, inside⟩, ?_⟩
      rintro s ⟨mem, a, _⟩
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq
      · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (rest.start_le tail) a) inside)
    · obtain ⟨s, ⟨mem, a, b⟩, unique⟩ := ih after
      refine ⟨s, ⟨List.mem_cons_of_mem _ mem, a, b⟩, ?_⟩
      rintro u ⟨hit, c, d⟩
      rcases List.mem_cons.mp hit with rfl | tail
      · exact False.elim (Nat.not_lt_of_ge after d)
      · exact unique _ ⟨tail, c, d⟩

end Trace
end Spec.CSS

namespace seedbed_css.tokenize

theorem tokenize_loop_spec (src : Slice U8) (ts : alloc.vec.Vec token.Token) (p : Usize)
    (room : src.length < Usize.max) (bound : ts.val.length ≤ p.val) (pos : p.val ≤ src.length) :
    tokenize_loop src ts p ⦃ r => r.val.map specToken =
      ts.val.map specToken ++ Spec.CSS.tokensFrom (specSource src) p.val ⦄ := by
  unfold tokenize_loop
  step as ⟨t, ht⟩
  have space := Nat.lt_of_le_of_lt (Nat.le_trans bound pos) room
  step with alloc.vec.Vec.push_spec ts t space as ⟨ys, more⟩
  split
  · have done : (specSource src).length ≤ p.val := by rw [specSource_length]; scalar_tac
    rw [Spec.CSS.tokensFrom_end done]
    rw [Spec.CSS.scan_eof done] at ht
    simp [more, ht]
  · have live : p.val < (specSource src).length := by rw [specSource_length]; scalar_tac
    have adv := Spec.CSS.scan_advances live
    rw [← ht] at adv
    have lo : p.val < t.stop.val := adv.2.1
    have hi : t.stop.val ≤ src.length := by rw [← specSource_length]; exact adv.2.2.1
    have bound' : ys.val.length ≤ t.stop.val := by
      rw [more, List.length_append, List.length_singleton]
      exact Nat.lt_of_le_of_lt bound lo
    apply WP.spec_mono (tokenize_loop_spec src ys t.stop room bound' hi)
    intro r hr
    rw [hr, more, List.map_append, List.append_assoc, Spec.CSS.tokensFrom_step live, ← ht]
    rfl
termination_by src.length - p.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

@[step]
theorem tokenize_spec (src : Slice U8) (room : src.length < Usize.max) :
    tokenize src ⦃ r => r.val.map specToken = Spec.CSS.tokenize (specSource src) ⦄ :=
  tokenize_loop_spec src (alloc.vec.Vec.new _) 0#usize room (Nat.zero_le _) (Nat.zero_le _)

theorem tokenize_exact (src : Slice U8) (room : src.length < Usize.max) :
    tokenize src ⦃ r => ∀ ts, r.val.map specToken = ts ↔ Spec.CSS.Tokenization (specSource src) ts ⦄ := by
  apply WP.spec_mono (tokenize_spec src room)
  intro r hr
  rw [hr]
  exact Spec.CSS.tokenize_exact _

theorem tokenize_lossless (src : Slice U8) (room : src.length < Usize.max) :
    tokenize src ⦃ r =>
      let ts := r.val.map specToken
      let input := specSource src
      Spec.CSS.Tokenization input ts ∧
      ts.length ≤ input.length + 1 ∧
      ts.Pairwise (fun a b => a.start < b.start ∧ a.stop ≤ b.start) ∧
      (∀ i, i < input.length → ∃! t, t ∈ ts ∧ t.start ≤ i ∧ i < t.stop) ∧
      ts.flatMap (Spec.CSS.Token.bytes input) = input ∧
      ∃ body, ts = body ++ [Spec.CSS.eof input.length] ∧ ∀ t ∈ body, t.kind ≠ .eof ⦄ := by
  apply WP.spec_mono (tokenize_spec src room)
  intro r hr
  rw [hr]
  have h := Spec.CSS.tokenize_trace (specSource src)
  exact ⟨h, by simpa only [Nat.zero_add] using h.length_bound, h.ordered,
    fun _ hi => h.covers (Nat.zero_le _) hi, h.lossless, h.final_eof⟩

end seedbed_css.tokenize
