import Proofs.Lexical.StackFields
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles

theorem open_field_eq (state : Lexer compact) (c : Context) (hs : StackInv state)
    (ht : (live state).head? = some c) (hp : c.part ≠ .Field)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    interpolated_string.open_field state c ⦃ r =>
      Moves state (afterLex r) (Spec.Lexical.open_field (stack state) state.pos.val) ⦄ := by
  obtain ⟨cs, hL⟩ := live_cons state c ht
  obtain ⟨hct, hle, hcsF, hbr, hch, htop⟩ := top_ctx state hs c cs hL
  have hdc : c.depth = state.depth := htop hp
  have hlen := bs_len state hs.1
  have hd' : c.depth.val = (state.brackets.val.take state.depth.val).length := by rw [hlen, hdc]
  have hchain : Chain (state.brackets.val.take state.depth.val) (c :: cs) := by
    have := hs.2.2.2.2.2.1
    rw [hL] at this
    exact this
  have hof : open_fields (stack state) = c.fields.val := by
    rw [stack, hL]
    exact open_fields_top _ c cs hd'
  have hdep := depth_stack state hs
  unfold interpolated_string.open_field interpolated_string.with_part
  split
  · next h =>
    have h3 : 3 ≤ c.fields.val := by simp [MAX_NESTED_FIELDS] at h; scalar_tac
    have h3' : MAX_EXPR_NESTING ≤ open_fields (stack state) := by rw [hof]; exact h3
    simp only [WP.spec_ok, Spec.Lexical.open_field, h3', ↓reduceIte]
    rfl
  · next h =>
    have h3 : c.fields.val < 3 := by simp [MAX_NESTED_FIELDS] at h; scalar_tac
    have hn3 : ¬ MAX_EXPR_NESTING ≤ open_fields (stack state) := by
      rw [hof]
      simp only [MAX_EXPR_NESTING]
      scalar_tac
    step as ⟨f, hf⟩
    step with open_raw state .Lbrace 125#u8 hs.1 hroom hpos as ⟨r, st1, hr⟩
    step as ⟨cf, hcf⟩
    rcases r with u | err <;> simp only [afterLex] at hr
    · cases cf with
      | Break e => cases e with
        | Ok x => exact nomatch x
        | Err e => simp [parser.unbranch] at hcf
      | Continue _ =>
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hr
      simp only []
      have hl1 : st1.context_levels.val ≤ st1.contexts.val.length := by
        rw [g5, g6]
        exact hs.2.2.1
      have h01 : 0 < st1.context_levels.val := by
        rw [g6]
        exact levels_pos state c cs hL
      step with replace_top_eq st1 _ hl1 h01 as ⟨st2, v, hst2, hv1, hv2⟩
      subst hst2
      have hn200 : ¬ MAXLEVEL ≤ depth (stack state) := by
        rw [hdep]
        simp only [MAXLEVEL]
        scalar_tac
      simp only [Spec.Lexical.open_field, hn3, hn200, ↓reduceIte]
      have hlive1 : live st1 = live state := by
        unfold live
        rw [g5, g6]
      have hlive2 : @live compact { st1 with contexts := v } =
          { c with depth := st1.depth, fields := f, part := .Field } :: cs := by
        unfold live
        dsimp only
        rw [hv2, hlive1, hL]
        rfl
      refine ⟨g7, ?_, ?_⟩
      · rw [stack, hlive2]
        dsimp only
        rw [g4, stack, hL]
        exact open_field_stack _ _ c _ cs hct hp hd' (by dsimp only; rw [g2, hlen])
          (by dsimp only; scalar_tac) rfl rfl
      · refine ⟨g3, by scalar_tac, hv1, by dsimp only; rw [g6]; exact hs.2.2.2.1, ?_, ?_, ?_⟩
        · dsimp only
          rw [g4]
          exact closers_push _ _ hs.2.2.2.2.1 (Or.inr (Or.inr rfl))
        · dsimp only
          rw [hlive2, g4]
          exact open_field_chain _ _ c _ cs hchain hd' (by dsimp only; rw [g2, hlen])
            (by dsimp only; scalar_tac) h3 rfl rfl rfl
        · intro c' hc' hp'
          rw [hlive2] at hc'
          cases hc'
          exact absurd rfl hp'
    · cases cf with
      | Continue x => simp [parser.unbranch] at hcf
      | Break e => cases e with
        | Ok x => exact nomatch x
        | Err e =>
      simp only [parser.unbranch, core.result.Result.Err.injEq] at hcf
      subst hcf
      obtain ⟨g1, rfl⟩ := hr
      have h200 : MAXLEVEL ≤ depth (stack state) := by
        rw [hdep]
        exact g1
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Spec.Lexical.open_field, hn3, h200, ↓reduceIte]
      simp only [Std.bind_tc_ok, Std.bind_ok, WP.spec_ok]
      rfl

theorem close_field_eq (state : Lexer compact) (c : Context) (hs : StackInv state)
    (ht : (live state).head? = some c) (hp : c.part ≠ .Text) (hd : c.depth = state.depth)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    interpolated_string.close_field state c ⦃ r => Moves state (afterLex r)
      (.ok (⟨.Rbrace, state.pos.val, state.pos.val + 1⟩, (stack state).drop 1)) ⦄ := by
  obtain ⟨cs, hL⟩ := live_cons state c ht
  obtain ⟨hct, hle, hcsF, hbr, hch, htop⟩ := top_ctx state hs c cs hL
  have hlen := bs_len state hs.1
  have hf0 : c.fields.val ≠ 0 := fun h => hp (hct.2.2.2.2 h)
  have h200 := hs.2.1
  have hdv : c.depth.val = state.depth.val := by rw [hd]
  have hchain : Chain (state.brackets.val.take state.depth.val) (c :: cs) := by
    have := hs.2.2.2.2.2.1
    rw [hL] at this
    exact this
  obtain ⟨pre, x, hbs⟩ : ∃ pre x, state.brackets.val.take state.depth.val = pre ++ [x] := by
    rcases List.eq_nil_or_concat (state.brackets.val.take state.depth.val) with h | ⟨pre, x, h⟩
    · have h1 := congrArg List.length h
      rw [hlen] at h1
      have h2 := hct.2.2.1
      simp only [List.length_nil] at h1
      scalar_tac
    · exact ⟨pre, x, by rw [h, List.concat_eq_append]⟩
  have hpl : state.depth.val = pre.length + 1 := by
    have h1 := congrArg List.length hbs
    rw [hlen] at h1
    simpa using h1
  have hx : x = 125#u8 := by
    apply UScalar.eq_of_val_eq
    apply hbr x
    rw [hdv, List.take_of_length_le (by rw [hlen]), hbs,
      List.drop_append_of_le_length (by scalar_tac)]
    simp
  have hst : stack state = build (pre ++ [x]) (c :: cs) := by rw [stack, hL, hbs]
  unfold interpolated_string.close_field interpolated_string.with_part
  step with close_raw state .Rbrace 125#u8 hs.1 hroom hpos as ⟨r, st1, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with u | err <;> simp only [afterLex] at hr
  · cases cf with
    | Break e => cases e with
      | Ok x => exact nomatch x
      | Err e => simp [parser.unbranch] at hcf
    | Continue _ =>
    obtain ⟨pre', hp', h1, h2, h3, h4, h5, h6⟩ := hr
    rw [hbs] at hp'
    obtain ⟨hpre, _⟩ := List.append_inj' hp' rfl
    subst hpre
    simp only []
    have hl1 : st1.context_levels.val ≤ st1.contexts.val.length := by
      rw [h4, h5]
      exact hs.2.2.1
    have h01 : 0 < st1.context_levels.val := by
      rw [h5]
      exact levels_pos state c cs hL
    have hlive1 : live st1 = live state := by
      unfold live
      rw [h4, h5]
    split
    · next hf1 =>
      step with replace_top_eq st1 _ hl1 h01 as ⟨st2, v, hst2, hv1, hv2⟩
      subst hst2
      have hlive2 : @live compact { st1 with contexts := v } =
          { c with depth := st1.depth, fields := 0#usize, part := .Text } :: cs := by
        unfold live
        dsimp only
        rw [hv2, hlive1, hL]
        rfl
      refine ⟨h6, ?_, ?_⟩
      · rw [stack, hlive2]
        dsimp only
        rw [h1, hst]
        exact close_field_stack pre x c _ cs (by rw [hdv, hpl]) (by dsimp only; scalar_tac)
          (by dsimp only; scalar_tac) rfl rfl
      · refine ⟨by dsimp only; rw [h3]; scalar_tac, by dsimp only; scalar_tac, hv1,
          by dsimp only; rw [h5]; exact hs.2.2.2.1, ?_, ?_, ?_⟩
        · dsimp only
          rw [h1]
          intro b hb
          exact hs.2.2.2.2.1 b (by rw [hbs]; exact List.mem_append_left _ hb)
        · dsimp only
          rw [hlive2, h1]
          exact close_field_chain pre x c _ cs (hbs ▸ hchain) (by rw [hdv, hpl])
            (by dsimp only; scalar_tac) (by dsimp only; scalar_tac) rfl (by simp)
        · intro c' hc' _
          rw [hlive2] at hc'
          cases hc'
          rfl
    · next hf1 =>
      step as ⟨g, hg⟩
      step with replace_top_eq st1 _ hl1 h01 as ⟨st2, v, hst2, hv1, hv2⟩
      subst hst2
      have hlive2 : @live compact { st1 with contexts := v } =
          { c with depth := st1.depth, fields := g, part := .ResumedSpec } :: cs := by
        unfold live
        dsimp only
        rw [hv2, hlive1, hL]
        rfl
      obtain ⟨n, hn⟩ : ∃ n, g.val = n + 1 := ⟨g.val - 1, by scalar_tac⟩
      refine ⟨h6, ?_, ?_⟩
      · rw [stack, hlive2]
        dsimp only
        rw [h1, hst]
        exact close_field_stack pre x c _ cs (by rw [hdv, hpl]) (by dsimp only; scalar_tac)
          (by dsimp only; scalar_tac)
          (by simp only [fieldsOf, hn, fieldOf, List.replicate_succ]) rfl
      · refine ⟨by dsimp only; rw [h3]; scalar_tac, by dsimp only; scalar_tac, hv1,
          by dsimp only; rw [h5]; exact hs.2.2.2.1, ?_, ?_, ?_⟩
        · dsimp only
          rw [h1]
          intro b hb
          exact hs.2.2.2.2.1 b (by rw [hbs]; exact List.mem_append_left _ hb)
        · dsimp only
          rw [hlive2, h1]
          exact close_field_chain pre x c _ cs (hbs ▸ hchain) (by rw [hdv, hpl])
            (by dsimp only; scalar_tac) (by dsimp only; scalar_tac) rfl
            (by simp only [reduceCtorEq, false_iff]; scalar_tac)
        · intro c' hc' _
          rw [hlive2] at hc'
          cases hc'
          rfl
  · exact absurd hx (hr.1 pre x hbs)

end Proofs.Lexical.Stacks
