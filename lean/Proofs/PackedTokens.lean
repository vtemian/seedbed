import Proofs.Parser.MemoRow
open Aeneas Aeneas.Std Result

namespace seedbed_python.packed

def endpoint (x : U32) : Usize := Usize.ofNat x.val (by scalar_tac)

theorem endpoint_val (x : U32) : (endpoint x).val = x.val := UScalar.ofNatCore_val_eq _

def TokenRow.decode (row : TokenRow) : token.Token :=
  ⟨row.kind, ⟨endpoint row.start, endpoint row.«end»⟩⟩

def PackedTokens.val (p : PackedTokens) : List token.Token :=
  p.rows.val.map TokenRow.decode ++ p.wide.val

abbrev emptyTokens : PackedTokens :=
  ⟨alloc.vec.Vec.new TokenRow, alloc.vec.Vec.new token.Token⟩

theorem empty_eq (capacity : Usize) (compact : Bool) :
    PackedTokens.empty capacity compact = ok emptyTokens := by
  cases compact <;> rfl

@[simp]
theorem empty_val : emptyTokens.val = [] := rfl

theorem empty_room : emptyTokens.val.length < Usize.max := by
  rw [empty_val]
  scalar_tac

def Wide : List token.Token → Prop
  | [] => True
  | t :: _ => U32.max < t.range.start.val ∨ U32.max < t.range.«end».val

theorem narrow_spec (t : token.Token) :
    narrow t ⦃ r => match r with
      | some row => row.decode = t
      | none => U32.max < t.range.start.val ∨ U32.max < t.range.«end».val ⦄ := by
  unfold narrow
  step as ⟨r, hr, hbig⟩
  by_cases hs : t.range.start.val ≤ U32.max
  · obtain ⟨x, rfl, hx⟩ := hr hs
    step as ⟨r, hr, hbig⟩
    by_cases he : t.range.«end».val ≤ U32.max
    · obtain ⟨y, rfl, hy⟩ := hr he
      have h1 : endpoint x = t.range.start := UScalar.eq_of_val_eq ((endpoint_val x).trans hx)
      have h2 : endpoint y = t.range.«end» := UScalar.eq_of_val_eq ((endpoint_val y).trans hy)
      simp only [WP.spec_ok, TokenRow.decode, h1, h2]
    · rw [hbig (by scalar_tac)]
      exact (WP.spec_ok _).mpr (Or.inr (Nat.lt_of_not_ge he))
  · rw [hbig (by scalar_tac)]
    exact (WP.spec_ok _).mpr (Or.inl (Nat.lt_of_not_ge hs))

theorem push_spec (p : PackedTokens) (t : token.Token) (h : p.val.length < Usize.max) :
    PackedTokens.push p t true ⦃ q =>
      q.val = p.val ++ [t] ∧ (Wide p.wide.val → Wide q.wide.val) ⦄ := by
  simp only [PackedTokens.val, List.length_append, List.length_map] at h
  unfold PackedTokens.push
  simp only [↓reduceIte, alloc.vec.Vec.is_empty, Std.bind_ok]
  split
  · rename_i hempty
    have hw : p.wide.val = [] := List.length_eq_zero_iff.mp (by simpa using hempty)
    step with narrow_spec t as ⟨r, hr⟩
    cases r with
    | some row =>
      step as ⟨rows, hrows⟩
      simp [PackedTokens.val, hrows, hw, hr]
    | none =>
      step as ⟨wide, hwide⟩
      simp [PackedTokens.val, hwide, hw, Wide, hr]
  · rename_i hne
    step as ⟨wide, hwide⟩
    have hn : p.wide.val ≠ [] := by simpa using hne
    refine ⟨by simp [PackedTokens.val, hwide], ?_⟩
    simp only [hwide]
    cases he : p.wide.val with
    | nil => exact (hn he).elim
    | cons t ts => exact id

theorem push_full_spec (p : PackedTokens) (t : token.Token) (h : p.val.length < Usize.max) :
    PackedTokens.push p t false ⦃ q =>
      q.rows = p.rows ∧ q.wide.val = p.wide.val ++ [t] ⦄ := by
  simp only [PackedTokens.val, List.length_append, List.length_map] at h
  unfold PackedTokens.push
  simp only [Bool.false_eq_true, ↓reduceIte]
  step as ⟨v, hv⟩
  exact hv

@[step]
theorem push_value (p : PackedTokens) (t : token.Token) (compact : Bool)
    (h : p.val.length < Usize.max) :
    PackedTokens.push p t compact ⦃ q => q.val = p.val ++ [t] ⦄ := by
  cases compact
  · apply WP.spec_mono (push_full_spec p t h)
    rintro q ⟨hr, hw⟩
    simp [PackedTokens.val, hr, hw]
  · exact WP.spec_mono (push_spec p t h) (fun _ hp => hp.1)

theorem from_tokens_loop_spec (tokens : Slice token.Token) (p : PackedTokens) (i : Usize)
    (hi : i.val ≤ tokens.length) (hp : p.val.length = i.val) :
    PackedTokens.from_tokens_loop tokens p i ⦃ q => q.val = p.val ++ tokens.val.drop i.val ∧
      (Wide p.wide.val → Wide q.wide.val) ⦄ := by
  unfold PackedTokens.from_tokens_loop
  dsimp only
  split
  · step as ⟨t, ht⟩
    step with push_spec p t (by scalar_tac) as ⟨p1, h1, hw⟩
    step as ⟨j, hj⟩
    step with from_tokens_loop_spec tokens p1 j (by scalar_tac)
      (by simp [h1, hp, hj]) as ⟨q, hq, hwq⟩
    refine ⟨?_, hwq ∘ hw⟩
    rw [hq, h1, hj, List.drop_eq_getElem_cons (by scalar_tac : i.val < tokens.val.length), ht]
    simp
  · simp [WP.spec_ok, List.drop_eq_nil_of_le (by scalar_tac : tokens.val.length ≤ i.val)]
termination_by tokens.length - i.val
decreasing_by scalar_decr_tac

theorem from_tokens_spec (tokens : Slice token.Token) :
    PackedTokens.from_tokens tokens ⦃ p => p.val = tokens.val ∧ Wide p.wide.val ⦄ := by
  unfold PackedTokens.from_tokens
  simp only [empty_eq, Std.bind_ok]
  step with from_tokens_loop_spec tokens emptyTokens 0#usize
    (by simp) (by simp) as ⟨q, hq, hw⟩
  exact ⟨by simpa using hq, hw trivial⟩

theorem all_narrow (tokens : Slice token.Token) (h : ∀ t ∈ tokens.val,
    t.range.start.val ≤ U32.max ∧ t.range.«end».val ≤ U32.max) :
    PackedTokens.from_tokens tokens ⦃ p =>
      p.wide.val = [] ∧ p.rows.val.map TokenRow.decode = tokens.val ⦄ := by
  apply WP.spec_mono (from_tokens_spec tokens)
  rintro p ⟨hp, hw⟩
  unfold PackedTokens.val at hp
  cases he : p.wide.val with
  | nil => simp [he] at hp; exact ⟨rfl, hp⟩
  | cons t ts =>
    have ht := h t (by rw [← hp, he]; simp)
    rw [he, Wide] at hw
    rcases hw with hs | he
    · exact (Nat.not_lt_of_le ht.1 hs).elim
    · exact (Nat.not_lt_of_le ht.2 he).elim

theorem len_spec (p : PackedTokens) (h : p.val.length ≤ Usize.max) :
    PackedTokens.len p ⦃ n => n.val = p.val.length ⦄ := by
  simp only [PackedTokens.val, List.length_append, List.length_map] at h ⊢
  unfold PackedTokens.len
  step*

theorem is_empty_spec (p : PackedTokens) (h : p.val.length ≤ Usize.max) :
    PackedTokens.is_empty p ⦃ b => b = true ↔ p.val = [] ⦄ := by
  unfold PackedTokens.is_empty
  step with len_spec p h as ⟨n, hn⟩
  rw [← List.length_eq_zero_iff, ← hn]
  simp
  exact ⟨fun he => by rw [he]; rfl, fun he => UScalar.eq_of_val_eq he⟩

@[step]
theorem unpack_spec (row : TokenRow) : TokenRow.unpack row ⦃ t => t = row.decode ⦄ := by
  unfold TokenRow.unpack
  step with parser.widen_exact as ⟨start, hs⟩
  step with parser.widen_exact as ⟨e, he⟩
  have h1 : start = endpoint row.start := UScalar.eq_of_val_eq (hs.trans (endpoint_val _).symm)
  have h2 : e = endpoint row.«end» := UScalar.eq_of_val_eq (he.trans (endpoint_val _).symm)
  rw [h1, h2]
  rfl

@[step]
theorem get_spec (p : PackedTokens) (i : Usize) :
    PackedTokens.get p i ⦃ r => r = p.val[i.val]? ⦄ := by
  unfold PackedTokens.get
  dsimp only
  split
  · step as ⟨row, hr⟩
    step with unpack_spec as ⟨t, ht⟩
    unfold PackedTokens.val
    rw [List.getElem?_append_left (by simp only [List.length_map]; scalar_tac),
      List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← hr, ht]
    rfl
  · step as ⟨j, hj⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hj
    unfold PackedTokens.val
    rw [List.getElem?_append_right (by simp only [List.length_map]; scalar_tac),
      List.length_map, ← hj]
    split
    · step as ⟨t, ht⟩
      rw [List.getElem?_eq_getElem (by scalar_tac), ht]
    · simp [WP.spec_ok, List.getElem?_eq_none (by scalar_tac : p.wide.val.length ≤ j.val)]

theorem round_trip (tokens : Slice token.Token) (i : Usize) :
    PackedTokens.from_tokens tokens ⦃ p =>
      (PackedTokens.get p i ⦃ t => t = tokens.val[i.val]? ⦄) ∧
      (PackedTokens.len p ⦃ n => n.val = tokens.length ⦄) ⦄ := by
  apply WP.spec_mono (from_tokens_spec tokens)
  rintro p ⟨hp, _⟩
  have hl : p.val.length ≤ Usize.max := by rw [hp]; scalar_tac
  exact ⟨by simpa [hp] using get_spec p i, by simpa [hp] using len_spec p hl⟩

theorem into_tokens_loop_spec (p : PackedTokens) (out : alloc.vec.Vec token.Token)
    (hl : p.val.length ≤ Usize.max) (hp : out.val ++ p.val.drop out.val.length = p.val) :
    PackedTokens.into_tokens_loop p.rows p.wide out ⦃ v => v.val = p.val ⦄ := by
  unfold PackedTokens.into_tokens_loop
  step with get_spec p out.len as ⟨r, hr⟩
  rw [hr]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  by_cases h : out.val.length < p.val.length
  · rw [List.getElem?_eq_getElem h]
    step as ⟨next, hn⟩
    rw [List.drop_eq_getElem_cons h] at hp
    exact into_tokens_loop_spec p next hl (by simpa [hn] using hp)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simpa [WP.spec_ok, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)] using hp
termination_by p.val.length - out.val.length
decreasing_by
  simp only [hn, List.length_append, List.length_singleton]
  scalar_tac

@[step]
theorem into_tokens_spec (p : PackedTokens) (hl : p.val.length ≤ Usize.max) :
    PackedTokens.into_tokens p ⦃ v => v.val = p.val ⦄ := by
  unfold PackedTokens.into_tokens alloc.vec.Vec.with_capacity
  simp only [alloc.vec.Vec.is_empty, Std.bind_ok]
  split
  · rename_i hempty
    have hr : p.rows.val = [] := by simpa using hempty
    simp [WP.spec_ok, PackedTokens.val, hr]
  · step with len_spec p hl
    exact into_tokens_loop_spec p (alloc.vec.Vec.new token.Token) hl (by simp)

theorem restore_spec (tokens : Slice token.Token) :
    (do
      let p ← PackedTokens.from_tokens tokens
      PackedTokens.into_tokens p) ⦃ v => v.deref = tokens ⦄ := by
  step with from_tokens_spec tokens as ⟨p, hp, _⟩
  step with into_tokens_spec p (by rw [hp]; scalar_tac) as ⟨v, hv⟩
  rw [Slice.eq_iff]
  simpa [alloc.vec.Vec.deref] using hv.trans hp

theorem restored_calls (source : Slice U8) (tokens : Slice token.Token)
    (rule : parser.dispatch.Rule) (arena : tree.Tree) :
    (do
      let p ← PackedTokens.from_tokens tokens
      PackedTokens.into_tokens p) ⦃ v =>
        parser.parse source v.deref = parser.parse source tokens ∧
        parser.parse_rule source v.deref rule = parser.parse_rule source tokens rule ∧
        check.check source v.deref arena = check.check source tokens arena ∧
        check.parse_checked source v.deref = check.parse_checked source tokens ⦄ := by
  apply WP.spec_mono (restore_spec tokens)
  intro v hv
  simp only [hv, and_self]

end seedbed_python.packed
