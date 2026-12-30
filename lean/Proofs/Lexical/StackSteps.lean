import Proofs.Lexical.StackOps
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles

theorem bs_len (state : Lexer compact) (hd : state.depth.val ≤ state.brackets.val.length) :
    (state.brackets.val.take state.depth.val).length = state.depth.val := by
  rw [List.length_take]
  exact Nat.min_eq_left hd

theorem depth_stack (state : Lexer compact) (hs : StackInv state) :
    depth (stack state) = state.depth.val := by
  rw [stack, depth_build _ _ hs.2.2.2.2.2.1, bs_len state hs.1]

theorem open_strings_stack (state : Lexer compact) :
    open_strings (stack state) = min state.context_levels.val state.contexts.val.length := by
  rw [stack, open_strings_build, live, List.length_reverse, List.length_take, Nat.min_comm]

theorem top_ctx (state : Lexer compact) (hs : StackInv state) (c : Context) (cs : List Context)
    (hL : live state = c :: cs) :
    Ctx c ∧ c.depth.val ≤ state.depth.val ∧ (∀ d ∈ cs, d.part = .Field) ∧
      (∀ b ∈ (state.brackets.val.take state.depth.val).take c.depth.val |>.drop (c.depth.val - c.fields.val),
        b.val = 125) ∧
      Chain ((state.brackets.val.take state.depth.val).take (c.depth.val - c.fields.val)) cs ∧
      (c.part ≠ .Field → c.depth = state.depth) := by
  obtain ⟨hd, _, _, _, _, hch, htop⟩ := hs
  rw [hL] at hch htop
  obtain ⟨h1, h2, h3, h4, h5⟩ := hch
  rw [bs_len state hd] at h2
  exact ⟨h1, h2, h3, h4, h5, htop c rfl⟩

theorem text_context_eq (state : Lexer compact) (hs : StackInv state) :
    text_context state ⦃ o => text_mode (stack state) = o.bind middleOf ∧
      ∀ c, o = some c → (live state).head? = some c ∧ c.part ≠ .Field ∧
        (c.quote.val = 39 ∨ c.quote.val = 34) ⦄ := by
  unfold text_context
  step with top_eq state hs.2.2.1 as ⟨o, ho⟩
  subst ho
  cases hL : live state with
  | nil =>
    simp only [List.head?_nil, WP.spec_ok, Option.bind_none, reduceCtorEq, false_implies,
      implies_true, and_true]
    rw [stack, hL]
    exact text_mode_nil _
  | cons c cs =>
    obtain ⟨hc, hle, _, _, _, htop⟩ := top_ctx state hs c cs hL
    have htm : text_mode (stack state) = middleOf c := by
      rw [stack, hL]
      apply text_mode_build _ c cs hc (by rw [bs_len state hs.1]; exact hle)
      intro hp
      rw [bs_len state hs.1, htop hp]
    simp only [List.head?_cons]
    unfold outside_field is_field
    cases hp : c.part with
    | Field =>
      simp only [Std.bind_ok, ↓reduceIte, WP.spec_ok]
      refine ⟨by simp only [htm, middleOf, hp, Option.bind_none], fun c' h => by cases h⟩
    | Text =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨by rw [htm]; rfl, fun c' h => ?_⟩
      cases h
      exact ⟨rfl, by simp [hp], hc.1⟩
    | Spec =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨by rw [htm]; rfl, fun c' h => ?_⟩
      cases h
      exact ⟨rfl, by simp [hp], hc.1⟩
    | ResumedSpec =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨by rw [htm]; rfl, fun c' h => ?_⟩
      cases h
      exact ⟨rfl, by simp [hp], hc.1⟩

theorem code_top (state : Lexer compact) (hs : StackInv state) (hcode : text_mode (stack state) = none) :
    ∀ c ∈ (live state).head?, c.part = .Field := by
  intro c hc
  cases hL : live state with
  | nil => rw [hL] at hc; cases hc
  | cons c' cs =>
    rw [hL] at hc
    cases hc
    obtain ⟨hct, hle, _, _, _, htop⟩ := top_ctx state hs c cs hL
    have htm : text_mode (stack state) = middleOf c := by
      rw [stack, hL]
      apply text_mode_build _ c cs hct (by rw [bs_len state hs.1]; exact hle)
      intro hp
      rw [bs_len state hs.1, htop hp]
    rw [htm] at hcode
    unfold middleOf at hcode
    cases hp : c.part <;> rw [hp] at hcode <;> simp_all

theorem strings_closed_eq (state : Lexer compact)
    (hl : state.context_levels.val ≤ state.contexts.val.length) :
    strings_closed state ⦃ r => (match r with
      | .Ok _ => none
      | .Err e => some (specErr e)) = open_string_at_end (stack state) ⦄ := by
  unfold strings_closed
  step with top_eq state hl as ⟨o, ho⟩
  subst ho
  rw [open_string_at_end, stack, innermost_build]
  cases (live state).head? with
  | none => simp
  | some c =>
    unfold interpolated_string.unterminated
    simp [specErr, interpolatedOf]

theorem head_le (state : Lexer compact) (hs : StackInv state) :
    ∀ c ∈ (live state).head?, c.depth.val ≤ (state.brackets.val.take state.depth.val).length := by
  intro c hc
  cases hL : live state with
  | nil => rw [hL] at hc; cases hc
  | cons c' cs =>
    rw [hL] at hc
    cases hc
    rw [bs_len state hs.1]
    exact (top_ctx state hs c cs hL).2.1

theorem levels_pos (state : Lexer compact) (c : Context) (cs : List Context) (hL : live state = c :: cs) :
    0 < state.context_levels.val := by
  rcases Nat.eq_zero_or_pos state.context_levels.val with h | h
  · simp [live, h] at hL
  · exact h

theorem live_cons (state : Lexer compact) (c : Context) (ht : (live state).head? = some c) :
    ∃ cs, live state = c :: cs := by
  cases hL : live state with
  | nil => rw [hL] at ht; cases ht
  | cons c' cs => rw [hL] at ht; cases ht; exact ⟨cs, rfl⟩

theorem closers_push (bs : List U8) (x : U8) (h : Closers bs)
    (hx : x.val = 41 ∨ x.val = 93 ∨ x.val = 125) : Closers (bs ++ [x]) := by
  intro b hb
  rcases List.mem_append.1 hb with g | g
  · exact h b g
  · rw [List.mem_singleton.1 g]
    exact hx

theorem chain_pop (pre : List U8) (L : List Context) (x : U8) (h : Chain (pre ++ [x]) L)
    (hle : ∀ c ∈ L.head?, c.depth.val ≤ pre.length) : Chain pre L := by
  cases L with
  | nil => trivial
  | cons c cs =>
    have hc : c.depth.val ≤ pre.length := hle c rfl
    obtain ⟨h1, _, h3, h4, h5⟩ := h
    refine ⟨h1, hc, h3, ?_, ?_⟩
    · rw [← List.take_append_of_le_length (l₂ := [x]) hc]
      exact h4
    · rw [← List.take_append_of_le_length (l₂ := [x]) (by scalar_tac)]
      exact h5

theorem top_not_bracket (c : Context) (s : Interpolated) (rest : Stack) :
    ∀ x ∈ (fieldsOf c ++ .string s :: rest).head?, ¬ ∃ k, x = .bracket k := by
  intro x hx
  unfold fieldsOf at hx
  split at hx
  · cases hx
    rintro ⟨k, hk⟩
    cases hk
  · cases hx
    rintro ⟨k, hk⟩
    cases hk

theorem bracket_top (state : Lexer compact) (hs : StackInv state)
    (hb : ∀ x ∈ (stack state).head?, ∃ k, x = .bracket k) :
    (live state = [] ∧ state.brackets.val.take state.depth.val = []) ∨
      ∃ pre x, state.brackets.val.take state.depth.val = pre ++ [x] ∧
        ∀ c ∈ (live state).head?, c.depth.val ≤ pre.length := by
  have hle := head_le state hs
  rcases List.eq_nil_or_concat (state.brackets.val.take state.depth.val) with h | ⟨pre, x, h⟩
  all_goals try rw [List.concat_eq_append] at h
  · left
    refine ⟨?_, h⟩
    cases hL : live state with
    | nil => rfl
    | cons c cs =>
      have hc := hle c (by rw [hL]; rfl)
      rw [h] at hc
      have hb' := hb
      rw [stack, hL, h, build_top [] c cs (by simpa using hc)] at hb'
      cases hh : (fieldsOf c ++ .string (interpolatedOf c) :: build (List.take (c.depth.val - c.fields.val) []) cs).head? with
      | none => simp at hh
      | some y => exact absurd (hb' y hh) (top_not_bracket c _ _ y hh)
  · right
    refine ⟨pre, x, h, ?_⟩
    intro c hc
    have hc' := hle c hc
    rw [h, List.length_append, List.length_singleton] at hc'
    rcases Nat.lt_or_ge c.depth.val (pre.length + 1) with g | g
    · scalar_tac
    · exfalso
      cases hL : live state with
      | nil => rw [hL] at hc; cases hc
      | cons c' cs =>
        rw [hL] at hc
        cases hc
        have hb' := hb
        rw [stack, hL, h, build_top _ c cs (by simp; scalar_tac)] at hb'
        cases hh : (fieldsOf c ++ .string (interpolatedOf c) ::
            build (List.take (c.depth.val - c.fields.val) (pre ++ [x])) cs).head? with
        | none => simp at hh
        | some y => exact absurd (hb' y hh) (top_not_bracket c _ _ y hh)

theorem field_context_eq (state : Lexer compact) (hs : StackInv state)
    (hcode : text_mode (stack state) = none) :
    field_context state ⦃ o => match o with
      | none => ∀ x ∈ (stack state).head?, ∃ k, x = .bracket k
      | some c => (live state).head? = some c ∧ c.part = .Field ∧ c.depth = state.depth ∧
          stack state = .field .expression :: (stack state).drop 1 ⦄ := by
  have hF := code_top state hs hcode
  unfold field_context
  step with top_eq state hs.2.2.1 as ⟨o, ho⟩
  subst ho
  cases hL : live state with
  | nil =>
    simp only [List.head?_nil, WP.spec_ok]
    intro x hx
    rw [stack, hL, build, bracketsOf] at hx
    cases hr : (state.brackets.val.take state.depth.val).reverse with
    | nil => rw [hr] at hx; cases hx
    | cons b r => rw [hr] at hx; cases hx; exact ⟨_, rfl⟩
  | cons c cs =>
    have hpF : c.part = .Field := hF c (by rw [hL]; rfl)
    obtain ⟨hct, hle, _, _, _, _⟩ := top_ctx state hs c cs hL
    simp only [List.head?_cons]
    unfold at_field_level is_field
    rw [hpF]
    simp only [Std.bind_ok, ↓reduceIte]
    split
    · next heq =>
      simp only [WP.spec_ok]
      refine ⟨by simp, hpF, heq, ?_⟩
      rw [stack, hL, build_top _ c cs (by rw [bs_len state hs.1, heq])]
      have h0 : c.fields.val ≠ 0 := fun h => by simp [hct.2.2.2.2 h] at hpF
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [fieldsOf, hn, fieldOf, hpF, List.cons_append, List.drop_one, List.tail_cons]
    · next hne =>
      simp only [WP.spec_ok]
      intro x hx
      have hlt : c.depth.val < state.depth.val := by
        rcases Nat.lt_or_ge c.depth.val state.depth.val with g | g
        · exact g
        · exact absurd (UScalar.eq_of_val_eq (by scalar_tac)) hne
      have hne' : (state.brackets.val.take state.depth.val).drop c.depth.val ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_drop, bs_len state hs.1] at this
        simp at this
        scalar_tac
      rw [stack, hL, build, List.append_assoc] at hx
      cases hr : (List.drop c.depth.val (state.brackets.val.take state.depth.val)).reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.1 hr) hne'
      | cons b r =>
        rw [bracketsOf, hr] at hx
        cases hx
        exact ⟨_, rfl⟩

theorem open_eq (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8) (hs : StackInv state)
    (hcode : text_mode (stack state) = none)
    (hk : (kind = .Lpar ∧ closing.val = 41) ∨ (kind = .Lsqb ∧ closing.val = 93) ∨
      (kind = .Lbrace ∧ closing.val = 125))
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    «open» state kind closing ⦃ r => Moves state (afterLex r)
      (if MAXLEVEL ≤ depth (stack state) then .error (.TooManyNestedBrackets state.pos.val)
       else .ok (⟨kind, state.pos.val, state.pos.val + 1⟩,
         .bracket (closing_kind kind) :: stack state)) ⦄ := by
  have hF := code_top state hs hcode
  apply WP.spec_mono (open_raw state kind closing hs.1 hroom hpos)
  intro out hr
  generalize afterLex out = r at hr ⊢
  rw [depth_stack state hs]
  cases r with
  | Err e =>
    obtain ⟨h1, rfl⟩ := hr
    have h2 : MAXLEVEL ≤ state.depth.val := h1
    simp only [h2, ↓reduceIte]
    rfl
  | Ok st =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    have h8 : ¬ MAXLEVEL ≤ state.depth.val := by simp only [MAXLEVEL]; scalar_tac
    simp only [h8, ↓reduceIte]
    have hx : closing.val = 41 ∨ closing.val = 93 ∨ closing.val = 125 := by
      rcases hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have hkind : closingOf closing.val = closing_kind kind := by
      rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [closingOf, closing_kind, h]
    have hlive : live st = live state := by unfold live; rw [h5, h6]
    obtain ⟨_, _, hl, hl149, hcl, hch, _⟩ := hs
    refine ⟨h7, ?_, ?_⟩
    · rw [stack, h4, hlive, build_push _ _ _ (head_le state ⟨‹_›, ‹_›, hl, hl149, hcl, hch, ‹_›⟩), hkind]
      rfl
    · refine ⟨h3, by scalar_tac, by rw [h5, h6]; exact hl, by rw [h6]; exact hl149, ?_, ?_, ?_⟩
      · rw [h4]
        exact closers_push _ _ hcl hx
      · rw [h4, hlive]
        exact chain_push _ _ _ hch
      · intro c hc hp
        rw [hlive] at hc
        exact absurd (hF c hc) hp

end Proofs.Lexical.Stacks
