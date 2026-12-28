import Proofs.TypeScript.Parser.ParserKnown
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tokens.Tokens

structure Sound (t : Tokens) (src : Slice U8) (mode : token.Mode) : Prop where
  size : t.slots.val.length = 64
  all : ∀ a ∈ t.slots.val, a.Of src ∧ a.mode = mode

private theorem new_loop_spec (src : Slice U8) (mode : token.Mode)
    (slots : alloc.vec.Vec reader.Ahead) (fit : slots.val.length ≤ 64)
    (all : ∀ a ∈ slots.val, a.Of src ∧ a.mode = mode) :
    new_loop src mode slots ⦃ out => out.val.length = 64 ∧
      ∀ a ∈ out.val, a.Of src ∧ a.mode = mode ⦄ := by
  unfold new_loop
  dsimp only [SLOTS]
  split
  next more =>
    have lt : slots.val.length < 64 := by simpa [SLOTS] using more
    apply WP.spec_bind (reader.Ahead.read_spec src _ mode)
    rintro a ⟨known, _, same⟩
    step with alloc.vec.Vec.push_spec slots a (by scalar_tac) as ⟨next, eq⟩
    apply new_loop_spec src mode next
    · simpa [eq] using lt
    · intro b mem
      rw [eq, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact all b mem
      · exact ⟨known, same⟩
  next stop =>
    rw [WP.spec_ok]
    exact ⟨Nat.le_antisymm fit (by simpa [SLOTS] using stop), all⟩
termination_by 64 - slots.val.length
decreasing_by
  rw [eq, List.length_append, List.length_singleton]
  exact Nat.sub_lt_sub_left lt (Nat.lt_succ_self _)

theorem new_spec (src : Slice U8) (mode : token.Mode) :
    Tokens.new src mode ⦃ t => t.Sound src mode ⦄ := by
  unfold Tokens.new alloc.vec.Vec.with_capacity
  apply WP.spec_bind (new_loop_spec src mode _ (by simp) (by simp))
  rintro slots ⟨size, all⟩
  rw [WP.spec_ok]
  exact ⟨size, all⟩

theorem load_spec {src : Slice U8} {mode : token.Mode} {t : Tokens} (h : t.Sound src mode)
    (pos : Usize) :
    t.load src pos mode ⦃ out => out.Sound src mode ∧
      ∃ a, out.at pos = ok a ∧ a.Of src ∧ a.pos = pos ∧ a.mode = mode ⦄ := by
  unfold load Tokens.at
  simp only [alloc.vec.Vec.index_slice_index]
  obtain ⟨slot, place, hs⟩ := file.result_of_spec
    (Usize.rem_spec pos (y := SLOTS) (by simp [SLOTS]))
  rw [place]
  simp only [Std.bind_ok]
  have inside : slot.val < t.slots.val.length := by
    rw [h.size, hs, show SLOTS.val = 64 by simp [SLOTS]]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨a, found, ha⟩ := file.result_of_spec (alloc.vec.Vec.index_usize_spec t.slots slot inside)
  have mem : a ∈ t.slots.val := by
    rw [ha]
    exact List.getElem_mem inside
  rw [found, Std.bind_ok]
  split
  next =>
    apply WP.spec_bind (reader.Ahead.read_spec src pos mode)
    rintro b ⟨known, at_pos, same⟩
    step as ⟨_, put, _, back⟩
    subst back
    refine ⟨⟨by simpa using h.size, ?_⟩, b, ?_, known, at_pos, same⟩
    · intro c hc
      rw [alloc.vec.Vec.set_val_eq] at hc
      rcases List.mem_or_eq_of_mem_set hc with old | rfl
      · exact h.all c old
      · exact ⟨known, same⟩
    · obtain ⟨c, found, hc⟩ := file.result_of_spec
        (alloc.vec.Vec.index_usize_spec (t.slots.set slot b) slot (by simpa using inside))
      rw [found, hc]
      simp
  next equal =>
    rw [WP.spec_ok]
    exact ⟨h, a, found, (h.all a mem).1, UScalar.eq_of_val_eq (by simpa using equal), (h.all a mem).2⟩

end seedbed_typescript.parser.driver.tokens.Tokens

namespace seedbed_typescript.parser.driver

theorem ahead_spec {β : Type} {src : reader.Input} {mode : token.Mode} {t : tokens.Tokens}
    (h : t.Sound src.src mode) (pos : Usize) {k : tokens.Tokens → reader.Input → Result β}
    {P : β → Prop}
    (go : ∀ t a, t.Sound src.src mode → a.Of src.src → a.pos = pos → a.mode = mode →
      WP.spec (k t (src.seeing a)) P) :
    WP.spec (do
      let t ← t.load src.src pos mode
      let i ← ahead src t pos
      k t i) P := by
  apply WP.spec_bind (tokens.Tokens.load_spec h pos)
  rintro out ⟨sound, a, found, known, place, same⟩
  rw [ahead, found, Std.bind_ok, Std.bind_ok]
  exact go out a sound known place same

end seedbed_typescript.parser.driver
