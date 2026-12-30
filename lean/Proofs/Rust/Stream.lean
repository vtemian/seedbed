import Proofs.Rust.Initial
import Proofs.Rust.Shebang
import Spec.Rust.Stream
open Aeneas

namespace Spec.Rust

theorem streamToken_eof {src : Source} {header : Nat × Nat}
    (hh : header.1 ≤ header.2 ∧ header.2 ≤ src.length) :
    streamToken src header src.length = .ok ⟨.eof, src.length, src.length⟩ := by
  simp [streamToken, Nat.not_lt_of_ge (Nat.le_trans hh.1 hh.2), Nat.not_lt_of_ge hh.2,
    scanInitial_eof]

theorem streamToken_bounds {src : Source} {header : Nat × Nat} {pos : Nat}
    (hh : header.1 ≤ header.2 ∧ header.2 ≤ src.length) (hp : pos < src.length) :
    match streamToken src header pos with
    | .ok t => t.Advances src.length pos
    | .error e => pos ≤ e.start ∧ e.start < e.stop ∧ e.stop ≤ src.length := by
  unfold streamToken
  by_cases hb : pos < header.1
  · rw [ite_eq_left hb]
    exact ⟨rfl, hb, Nat.le_trans hh.1 hh.2, by simp⟩
  rw [ite_eq_right hb]
  by_cases hs : pos < header.2
  · rw [ite_eq_left hs]
    exact ⟨rfl, hs, hh.2, by simp⟩
  rw [ite_eq_right hs]
  have h := scanInitial_bounds hp
  rcases he : scanInitial src pos with e | (_ | t)
  · rw [he] at h
    exact h
  · dsimp only
    rcases hr : readCharacter src pos with i | (_ | ⟨c, next⟩)
    · exact ⟨Nat.le_refl _, Nat.lt_succ_self _, hp⟩
    · exact (hp.ne ((readCharacter_eof _ _).mp hr)).elim
    · exact ⟨Nat.le_refl _, (readCharacter_progress hr).2⟩
  · rw [he] at h
    exact h

def StreamResult (size pos limit : Nat) : Except LexError (List Token) → Prop
  | .ok ts => Partition size pos ts ∧ ts.length ≤ limit
  | .error e =>
    (e.issue = .tokenLimit ∧ pos + limit ≤ e.start ∧ e.start = e.stop ∧ e.stop ≤ size) ∨
    (pos ≤ e.start ∧ e.start < e.stop ∧ e.stop ≤ size)

theorem streamFrom_result {src : Source} {header : Nat × Nat} {pos : Nat}
    (hh : header.1 ≤ header.2 ∧ header.2 ≤ src.length) (hp : pos ≤ src.length) (limit : Nat) :
    StreamResult src.length pos limit (streamFrom src header pos limit) := by
  induction limit generalizing pos with
  | zero => exact Or.inl ⟨rfl, Nat.le_refl _, rfl, hp⟩
  | succ n ih =>
    rw [streamFrom]
    rcases Nat.eq_or_lt_of_le hp with rfl | live
    · rw [streamToken_eof hh]
      simp only [↓reduceIte]
      exact ⟨.done, Nat.succ_le_succ (Nat.zero_le _)⟩
    have bounds := streamToken_bounds hh live
    cases he : streamToken src header pos with
    | error e =>
      rw [he] at bounds
      exact Or.inr bounds
    | ok t =>
      rw [he] at bounds
      change t.Advances src.length pos at bounds
      have lo := bounds.2.1
      dsimp only
      rw [ite_eq_right live.ne]
      specialize ih bounds.2.2.1
      cases hr : streamFrom src header t.stop n with
      | error e =>
        rw [hr] at ih
        rcases ih with ⟨kind, a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨kind, by scalar_tac, b, c⟩
        · exact Or.inr ⟨Nat.le_trans lo.le a, b, c⟩
      | ok ts =>
        rw [hr] at ih
        exact ⟨.more bounds ih.1, Nat.succ_le_succ ih.2⟩

theorem streamFrom_budget {src : Source} {header : Nat × Nat} {pos n : Nat} {ts : List Token}
    (hh : header.1 ≤ header.2 ∧ header.2 ≤ src.length) (hp : pos ≤ src.length)
    (h : streamFrom src header pos n = .ok ts) (limit : Nat) :
    streamFrom src header pos limit =
      match ts[limit]? with
      | some t => .error ⟨.tokenLimit, t.start, t.start⟩
      | none => .ok ts := by
  induction n generalizing pos ts limit with
  | zero => cases h
  | succ n ih =>
    cases limit with
    | zero =>
      have result := streamFrom_result hh hp (n + 1)
      rw [h] at result
      cases result.1 with
      | done => rfl
      | more step _ => simp [streamFrom, step.1]
    | succ limit =>
      rw [streamFrom] at h ⊢
      rcases Nat.eq_or_lt_of_le hp with rfl | live
      · simp [streamToken_eof hh] at h
        subst ts
        simp [streamToken_eof hh]
      have bounds := streamToken_bounds hh live
      cases he : streamToken src header pos with
      | error e => simp [he] at h
      | ok t =>
        rw [he] at bounds h
        change t.Advances src.length pos at bounds
        simp only [ite_eq_right live.ne] at h ⊢
        cases hr : streamFrom src header t.stop n with
        | error e => rw [hr] at h; cases h
        | ok rest =>
          rw [hr] at h
          cases h
          rw [ih bounds.2.2.1 hr limit, List.getElem?_cons_succ]
          cases rest[limit]? <;> rfl

theorem tokenizeInitial_result (src : Source) (maxIndex limit : Nat) :
    StreamResult src.length 0 (min limit (maxIndex / 32)) (tokenizeInitial src maxIndex limit) := by
  unfold tokenizeInitial
  split
  · exact Or.inr ⟨Nat.zero_le _, by dsimp; scalar_tac, Nat.le_refl _⟩
  rcases h : sourcePrefix src with i | ⟨bom, body⟩
  · have hi := ((validateUtf8_error _ _).mp (sourcePrefix_error.mp h)).1
    exact Or.inr ⟨Nat.zero_le _, Nat.lt_succ_self _, hi⟩
  · exact streamFrom_result (header := (bom, body)) (sourcePrefix_bounds h).2 (Nat.zero_le _) _

namespace Partition

variable {size pos : Nat} {ts : List Token}

theorem joined (h : Partition size pos ts) : Joined pos ts := by
  induction h with
  | done => exact ⟨rfl, trivial⟩
  | more step _ ih => exact ⟨step.1, ih⟩

theorem count (h : Partition size pos ts) : pos + ts.length ≤ size + 1 := by
  induction h with
  | done => exact Nat.le_refl _
  | more step _ ih =>
    have lo := step.2.1
    rw [List.length_cons]
    scalar_tac

theorem eof (h : Partition size pos ts) :
    ∃ body, ts = body ++ [⟨.eof, size, size⟩] ∧ ∀ t ∈ body, t.kind ≠ .eof := by
  induction h with
  | done => exact ⟨[], rfl, by simp⟩
  | @more _ t _ step _ ih =>
    obtain ⟨body, rfl, hn⟩ := ih
    exact ⟨t :: body, rfl, List.forall_mem_cons.mpr ⟨step.2.2.2, hn⟩⟩

theorem rebuild {src : Source} (h : Partition src.length pos ts) :
    ts.flatMap (Token.bytes src) = src.drop pos := by
  induction h with
  | done => simp [Token.bytes]
  | @more p t _ step _ ih =>
    rw [List.flatMap_cons, ih, Token.bytes, step.1]
    have he : (src.drop p).drop (t.stop - p) = src.drop t.stop := by
      rw [List.drop_drop, Nat.add_sub_of_le step.2.1.le]
    rw [← he, List.take_append_drop]

theorem starts (h : Partition size pos ts) {t : Token} (mem : t ∈ ts) : pos ≤ t.start := by
  induction h with
  | done =>
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_refl _
  | more step _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact step.1.symm.le
    · exact Nat.le_trans step.2.1.le (ih rest)

theorem covers (h : Partition size pos ts) {i : Nat} (lo : pos ≤ i) (hi : i < size) :
    ∃! t, t ∈ ts ∧ t.start ≤ i ∧ i < t.stop := by
  induction h with
  | done => exact (Nat.not_lt_of_ge lo hi).elim
  | @more p t ts step rest ih =>
    rcases Nat.lt_or_ge i t.stop with inside | after
    · refine ⟨t, ⟨List.mem_cons_self, step.1.symm ▸ lo, inside⟩, ?_⟩
      rintro s ⟨mem, a, _⟩
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq
      · exact (Nat.not_lt_of_ge (Nat.le_trans (rest.starts tail) a) inside).elim
    · obtain ⟨s, ⟨mem, a, b⟩, unique⟩ := ih after
      refine ⟨s, ⟨List.mem_cons_of_mem _ mem, a, b⟩, ?_⟩
      rintro u ⟨hit, c, d⟩
      rcases List.mem_cons.mp hit with rfl | tail
      · exact (Nat.not_lt_of_ge after d).elim
      · exact unique _ ⟨tail, c, d⟩

end Partition
end Spec.Rust
