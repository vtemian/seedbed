import Proofs.CSS.Parse
import Proofs.CSS.Perform
open Aeneas Aeneas.Std Result

namespace seedbed_css.parser

namespace CssBuild

private theorem drop_cons (ts : Slice token.Token) (i : Usize) {t : Spec.CSS.Token}
    {rest : List Spec.CSS.Token} (eq : (ts.val.map specToken).drop i.val = t :: rest) :
    ∃ lt : i.val < ts.length, specToken ts.val[i.val] = t ∧
      (ts.val.map specToken).drop (i.val + 1) = rest := by
  have lt : i.val < ts.length := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [List.drop_eq_nil_of_le (by rw [List.length_map]; exact ge)] at eq
    contradiction
  rw [← List.map_drop, List.drop_eq_getElem_cons lt, List.map_cons, List.map_drop] at eq
  exact ⟨lt, List.cons.inj eq⟩

theorem walk_loop_spec (s : CssBuild) (src : Slice U8) (ts : Slice token.Token)
    (table : links.CssLinks) (i : Usize) (h : Valid s) (room : 3 * src.length + 2 ≤ Usize.max)
    {p : Nat} {rest : List Spec.CSS.Token}
    (trace : Spec.CSS.Trace src.length (Spec.CSS.scan (specSource src)) p rest)
    (suffix : (ts.val.map specToken).drop i.val = rest) (bound : s.view.count ≤ 3 * p) :
    walk_loop s src ts table i ⦃ r => Valid r ∧ r.view.count ≤ 3 * src.length ∧
      r.view = Spec.CSS.Build.walk (specSource src) (ts.val.map specToken)
        (specLinks table) s.view i.val rest ⦄ := by
  induction trace generalizing s i with
  | done =>
    obtain ⟨lt, head, _⟩ := drop_cons ts i suffix
    unfold walk_loop
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    rw [← ht] at head
    have eof : specKind t.kind = .eof := congrArg Spec.CSS.Token.kind head
    rw [hb, eof, ite_eq_left (by rfl)]
    exact (WP.spec_ok _).mpr ⟨h, bound, rfl⟩
  | @step p x rest _ live _ ih =>
    obtain ⟨lt, head, tail⟩ := drop_cons ts i suffix
    unfold walk_loop
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    have kind : specKind t.kind = x.kind := congrArg Spec.CSS.Token.kind (ht ▸ head)
    rw [hb, kind, ite_eq_right (by simpa only [specKind, beq_iff_eq] using live.2.2.2)]
    have grow : s.view.count + 3 ≤ 3 * x.stop := by
      have inc := Nat.mul_le_mul_left 3 (show p + 1 ≤ x.stop from live.2.1)
      rw [Nat.mul_succ] at inc
      exact (Nat.add_le_add_right bound 3).trans inc
    have space : s.view.count + 3 ≤ Usize.max :=
      (grow.trans (Nat.mul_le_mul_left 3 live.2.2.1)).trans (by scalar_tac)
    step with act_spec s src ts table i h space lt as ⟨u, hu, eu⟩
    step as ⟨j, hj⟩
    rw [head] at eu
    rw [Spec.CSS.Build.walk, ite_eq_right live.2.2.2, ← eu, ← hj]
    exact ih u j hu (by rw [hj]; exact tail) (by
      rw [eu]; exact (Spec.CSS.Build.count_act _ _ _ _ _ _).trans grow)

theorem drain_loop_spec (s : CssBuild) (size : Usize) (block : Bool) (h : Valid s)
    (room : s.view.count ≤ Usize.max) (ms : List Spec.CSS.Mark) (pending : s.view.pending = ms) :
    drain_loop s size block ⦃ r =>
      let u : CssBuild := ⟨r.1, r.2.1, r.2.2⟩
      Valid u ∧ u.view.count = s.view.count ∧
        u.view = ⟨[], Spec.CSS.Build.drain size.val block s.view.rows ms⟩ ⦄ := by
  induction ms generalizing s block with
  | nil =>
    have zero := h.depth
    rw [pending, List.length_nil] at zero
    unfold drain_loop
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨h, rfl, by rw [Spec.CSS.Build.drain, ← pending]⟩
  | cons m ms ih =>
    have live := h.depth
    rw [pending, List.length_cons] at live
    unfold drain_loop
    rw [ite_eq_left (by scalar_tac)]
    step with at_depth_spec s 0#usize h as ⟨top, ht⟩
    step with end_mark_spec s size block h room as ⟨u, hu, eu⟩
    step as ⟨next, hn⟩
    have kind : specBranch top = m.kind := by
      rw [ht, Spec.CSS.Build.atDepth, pending]
      rfl
    have count : u.view.count = s.view.count := by rw [eu, Spec.CSS.Build.count_endMark]
    rw [Spec.CSS.Build.endMark, pending] at eu
    apply WP.spec_mono (ih u next hu (count.le.trans room) (by rw [eu]))
    rintro r ⟨hr, len, eq⟩
    exact ⟨hr, len.trans count, eq.trans (by rw [hn, kind, eu, Spec.CSS.Build.drain]; rfl)⟩

@[step]
theorem drain_spec (s : CssBuild) (size : Usize) (h : Valid s) (room : s.view.count ≤ Usize.max) :
    drain s size ⦃ r => Valid r ∧ r.view.count = s.view.count ∧
      r.view = ⟨[], s.view.finish size.val⟩ ⦄ := by
  unfold drain
  apply WP.spec_bind (drain_loop_spec s size false h room _ rfl)
  rintro ⟨slots, depth, rows⟩ post
  exact (WP.spec_ok _).mpr post

@[step]
theorem trailer_spec (s : CssBuild) (size : Usize) (h : Valid s)
    (room : s.view.count + 2 ≤ Usize.max) :
    trailer s size ⦃ r => r.rows.val.map specRow = Spec.CSS.trailer size.val s.view.rows ⦄ := by
  unfold trailer
  step with leaf_spec s ⟨.Eof, size, size⟩ h (by scalar_tac) as ⟨u, hu, eu⟩
  have count := hu.count
  rw [eu, Spec.CSS.Build.count_leaf] at count
  have rows : u.rows.val.map specRow = s.view.rows ++ [Spec.CSS.eofRow size.val s.view.rows.length] :=
    congrArg Spec.CSS.Build.rows eu
  step as ⟨v, hv⟩
  simp only [hv, List.map_append, rows, List.append_assoc, Spec.CSS.trailer]
  rfl

end CssBuild

@[step]
theorem parse_spec (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse src ⦃ rows => rows.val.map specRow = Spec.CSS.parse (specSource src) ⦄ := by
  unfold parse Spec.CSS.parse
  step as ⟨s, hs, empty⟩
  step with tokenize.tokenize_spec src (by scalar_tac) as ⟨tokens, ht⟩
  step as ⟨table, he⟩
  let ts := alloc.vec.Vec.deref tokens
  have eq : ts.val.map specToken = Spec.CSS.tokenize (specSource src) := by
    simp [ts, alloc.vec.Vec.deref, ht]
  have trace := Spec.CSS.tokenize_trace (specSource src)
  unfold Spec.CSS.Tokenization at trace
  rw [specSource_length] at trace
  step with CssBuild.walk_loop_spec s src ts table 0#usize hs room trace eq
    (by rw [empty]; exact Nat.le_refl _) as ⟨u, hu, bound, walk⟩
  step with CssBuild.drain_spec u (Slice.len src) hu (by scalar_tac) as ⟨v, hv, count, finish⟩
  step with CssBuild.trailer_spec v (Slice.len src) hv (by scalar_tac) as ⟨w, hw⟩
  change specLinks table = Spec.CSS.componentEnds (ts.val.map specToken) at he
  rw [hw, finish, walk, he, eq, empty, specSource_length]
  rfl

theorem parse_exact (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse src ⦃ r => ∀ rows, r.val.map specRow = rows ↔ Spec.CSS.Exact (specSource src) rows ⦄ := by
  apply WP.spec_mono (parse_spec src room)
  intro r hr rows
  rw [hr]
  exact Spec.CSS.parse_exact

theorem parse_lossless (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse src ⦃ r =>
      let rows := r.val.map specRow
      let input := specSource src
      Spec.CSS.File rows src.length ∧ rows.length ≤ 3 * src.length + 2 ∧
      rows.flatMap Spec.CSS.Row.tokens = Spec.CSS.tokenize input ∧
      (rows.flatMap Spec.CSS.Row.tokens).flatMap (Spec.CSS.Token.bytes input) = input ∧
      (∃! v, Spec.CSS.Means rows 0 rows.length v) ∧
      ∀ v, Spec.CSS.Means rows 0 rows.length v →
        Spec.CSS.Tree input v ∧ v.rows 0 = rows ∧ v.tokens = Spec.CSS.tokenize input ∧
          v.tokens.flatMap (Spec.CSS.Token.bytes input) = input ⦄ := by
  apply WP.spec_mono (parse_spec src room)
  intro r hr
  dsimp only
  rw [hr, ← specSource_length]
  obtain ⟨file, tokens, length⟩ := Spec.CSS.parse_properties (specSource src)
  obtain ⟨body, iff⟩ := file.interpret
  refine ⟨file, length, tokens, Spec.CSS.parse_lossless _,
    ⟨_, (iff _).mpr rfl, fun v h => (iff v).mp h⟩, ?_⟩
  intro v h
  have tree : Spec.CSS.Tree (specSource src) v := ⟨_, Spec.CSS.parse_exact.mp rfl, h⟩
  exact ⟨tree, tree.encode⟩

theorem parse_passes (src : Slice U8) (room : 3 * src.length + 2 ≤ Usize.max) :
    parse src ⦃ rows =>
      file.check (alloc.vec.Vec.deref rows) (Slice.len src) ⦃ b => b = true ⦄ ⦄ := by
  apply WP.spec_mono (parse_spec src room)
  intro rows eq
  apply WP.spec_mono (file.check_spec _ _)
  intro b iff
  apply iff.mpr
  simpa [alloc.vec.Vec.deref, eq, specSource_length] using (Spec.CSS.parse_properties (specSource src)).1

end seedbed_css.parser
