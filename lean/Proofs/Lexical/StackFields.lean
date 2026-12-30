import Proofs.Lexical.StackSteps
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles

theorem close_eq (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8) (hs : StackInv state)
    (hb : ∀ x ∈ (stack state).head?, ∃ k, x = .bracket k)
    (hk : (kind = .Rpar ∧ closing.val = 41) ∨ (kind = .Rsqb ∧ closing.val = 93) ∨
      (kind = .Rbrace ∧ closing.val = 125))
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    close state kind closing ⦃ r => Moves state (afterLex r) (match close_bracket (stack state) kind with
      | some rest => .ok (⟨kind, state.pos.val, state.pos.val + 1⟩, rest)
      | none => .error (.UnmatchedBracket state.pos.val)) ⦄ := by
  apply WP.spec_mono (close_raw state kind closing hs.1 hroom hpos)
  intro out hr
  generalize afterLex out = r at hr ⊢
  have hs' := hs
  obtain ⟨hd, h200, hl, hl149, hcl, hch, htop⟩ := hs'
  rcases bracket_top state hs hb with ⟨hL, hbs⟩ | ⟨pre, x, hbs, hle⟩
  · have hst : stack state = [] := by rw [stack, hL, hbs]; rfl
    rw [hst]
    cases r with
    | Ok st =>
      obtain ⟨pre, hp, _⟩ := hr
      rw [hbs] at hp
      simp at hp
    | Err e =>
      obtain ⟨_, rfl⟩ := hr
      rfl
  · have hst : stack state = .bracket (closingOf x.val) :: build pre (live state) := by
      rw [stack, hbs, build_push _ _ _ hle]
    have hx : x.val = 41 ∨ x.val = 93 ∨ x.val = 125 := hcl x (by rw [hbs]; simp)
    have hiff : (closingOf x.val == kind) = true ↔ x = closing := by
      constructor
      · intro h
        apply UScalar.eq_of_val_eq
        rcases hk with ⟨rfl, hcv⟩ | ⟨rfl, hcv⟩ | ⟨rfl, hcv⟩ <;> rcases hx with hxv | hxv | hxv <;>
          simp [closingOf, hxv, hcv] at h ⊢
      · rintro rfl
        rcases hk with ⟨rfl, hcv⟩ | ⟨rfl, hcv⟩ | ⟨rfl, hcv⟩ <;> simp [closingOf, hcv]
    have hdl := congrArg List.length hbs
    rw [bs_len state hd, List.length_append, List.length_singleton] at hdl
    rw [hst]
    simp only [close_bracket]
    cases r with
    | Ok st =>
      obtain ⟨pre', hp, h1, h2, h3, h4, h5, h6⟩ := hr
      rw [hbs] at hp
      obtain ⟨hpre, hxc⟩ := List.append_inj' hp rfl
      have hxc' : x = closing := by simpa using hxc
      have hc : (closingOf x.val == kind) = true := hiff.2 hxc'
      simp only [hc, ↓reduceIte]
      have hlive : live st = live state := by unfold live; rw [h4, h5]
      refine ⟨h6, ?_, ?_⟩
      · rw [stack, h1, hlive, hpre]
      · refine ⟨?_, by scalar_tac, by rw [h4, h5]; exact hl, by rw [h5]; exact hl149, ?_, ?_, ?_⟩
        · rw [h3]
          scalar_tac
        · rw [h1, ← hpre]
          intro b hb'
          exact hcl b (by rw [hbs]; exact List.mem_append_left _ hb')
        · rw [h1, hlive, ← hpre]
          exact chain_pop pre (live state) x (hbs ▸ hch) hle
        · intro c hc hp
          rw [hlive] at hc
          have e1 := htop c hc hp
          have e2 := hle c hc
          rw [e1] at e2
          scalar_tac
    | Err e =>
      obtain ⟨hne, rfl⟩ := hr
      have hc : (closingOf x.val == kind) = false := by
        cases h : (closingOf x.val == kind) with
        | false => rfl
        | true => exact absurd (hiff.1 h) (hne pre x hbs)
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem open_field_stack (bs : List U8) (x : U8) (c c' : Context) (cs : List Context) (hc : Ctx c)
    (hp : c.part ≠ .Field) (hd : c.depth.val = bs.length) (hd' : c'.depth.val = bs.length + 1)
    (hf' : c'.fields.val = c.fields.val + 1) (hpart : c'.part = .Field)
    (hi : interpolatedOf c' = interpolatedOf c) :
    build (bs ++ [x]) (c' :: cs) = .field .expression :: resume (build bs (c :: cs)) := by
  rw [build_top _ c' cs (by simp [hd']), build_top _ c cs hd, resume_top c hc hp, hi]
  have e1 : fieldsOf c' =
      .field .expression :: List.replicate c.fields.val (.field .resumed_format_spec) := by
    simp only [fieldsOf, hf', hpart, fieldOf]
  have e2 : (bs ++ [x]).take (c'.depth.val - c'.fields.val) = bs.take (c.depth.val - c.fields.val) := by
    rw [List.take_append_of_le_length (by scalar_tac)]
    congr 1
    scalar_tac
  rw [e1, e2]
  rfl

theorem open_field_chain (bs : List U8) (x : U8) (c c' : Context) (cs : List Context)
    (h : Chain bs (c :: cs)) (hd : c.depth.val = bs.length) (hd' : c'.depth.val = bs.length + 1)
    (hf' : c'.fields.val = c.fields.val + 1) (hf3 : c.fields.val < 3) (hpart : c'.part = .Field)
    (hq : c'.quote = c.quote) (hx : x.val = 125) : Chain (bs ++ [x]) (c' :: cs) := by
  obtain ⟨⟨hq1, _, hfd, _⟩, _, hcs, hbr, hch⟩ := h
  have e : c'.depth.val - c'.fields.val = c.depth.val - c.fields.val := by scalar_tac
  have hz : c'.fields.val ≠ 0 := by rw [hf']; exact Nat.succ_ne_zero _
  refine ⟨⟨by rw [hq]; exact hq1, by scalar_tac, by scalar_tac, by rw [hpart]; simp [hz]⟩,
    by simp; scalar_tac, hcs, ?_, ?_⟩
  · intro b hb
    rw [e, List.take_of_length_le (by simp; scalar_tac),
      List.drop_append_of_le_length (by scalar_tac)] at hb
    rcases List.mem_append.1 hb with g | g
    · apply hbr
      rw [List.take_of_length_le (by scalar_tac)]
      exact g
    · rw [List.mem_singleton.1 g]
      exact hx
  · rw [e, List.take_append_of_le_length (by scalar_tac)]
    exact hch

theorem close_field_stack (pre : List U8) (x : U8) (c c' : Context) (cs : List Context)
    (hd : c.depth.val = pre.length + 1) (hd' : c'.depth.val = pre.length)
    (hf' : c'.fields.val + 1 = c.fields.val)
    (hfo : fieldsOf c' = List.replicate c'.fields.val (.field .resumed_format_spec))
    (hi : interpolatedOf c' = interpolatedOf c) :
    build pre (c' :: cs) = (build (pre ++ [x]) (c :: cs)).drop 1 := by
  rw [build_top _ c' cs hd', build_top _ c cs (by simp [hd]), hfo, hi]
  have e2 : (pre ++ [x]).take (c.depth.val - c.fields.val) = pre.take (c'.depth.val - c'.fields.val) := by
    rw [List.take_append_of_le_length (by scalar_tac)]
    congr 1
    scalar_tac
  rw [e2]
  simp only [fieldsOf, ← hf', fieldOf, List.cons_append, List.drop_one, List.tail_cons]

theorem close_field_chain (pre : List U8) (x : U8) (c c' : Context) (cs : List Context)
    (h : Chain (pre ++ [x]) (c :: cs)) (hd : c.depth.val = pre.length + 1)
    (hd' : c'.depth.val = pre.length) (hf' : c'.fields.val + 1 = c.fields.val)
    (hq : c'.quote = c.quote) (htx : c'.part = .Text ↔ c'.fields.val = 0) : Chain pre (c' :: cs) := by
  obtain ⟨⟨hq1, _, hfd, _⟩, _, hcs, hbr, hch⟩ := h
  have e : c'.depth.val - c'.fields.val = c.depth.val - c.fields.val := by scalar_tac
  refine ⟨⟨by rw [hq]; exact hq1, by scalar_tac, by scalar_tac, htx⟩, by scalar_tac, hcs, ?_, ?_⟩
  · intro b hb
    rw [e, List.take_of_length_le (by scalar_tac)] at hb
    apply hbr
    rw [List.take_of_length_le (by simp; scalar_tac), List.drop_append_of_le_length (by scalar_tac)]
    exact List.mem_append_left _ hb
  · rw [e, ← List.take_append_of_le_length (l₂ := [x]) (by scalar_tac)]
    exact hch

end Proofs.Lexical.Stacks
