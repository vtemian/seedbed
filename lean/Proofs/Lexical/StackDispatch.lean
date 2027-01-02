import Proofs.Lexical.StackOperator
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles seedbed_python.parser

theorem symbol_at (source : Slice U8) (st : Stack) (i x : Nat) (hx : (specSrc source).getD i 0 = x)
    (hne : x ≠ 33) (k : Spec.TokenKind) (n : Nat)
    (hw : ∀ b c, (longest_symbol OP_outside_fields [x, b, c]).map (fun op => (op.2, op.1.length)) =
      some (k, n)) :
    ∃ text, longest_symbol (code_symbols st) ((specSrc source).drop i) = some (text, k) ∧
      text.length = n := by
  apply symbol_of_map
  rw [code_map st _ i (by rw [hx]; exact hne), hx]
  exact hw _ _

theorem closing_bracket_stack (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8)
    (hs : StackInv state) (hcode : text_mode (stack state) = none)
    (hk : (kind = .Rpar ∧ closing.val = 41) ∨ (kind = .Rsqb ∧ closing.val = 93))
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    lex_closing_bracket state kind closing ⦃ r => Moves state (afterLex r)
      (match close_bracket (stack state) kind with
       | some rest => .ok (⟨kind, state.pos.val, state.pos.val + 1⟩, rest)
       | none => .error (.UnmatchedBracket state.pos.val)) ⦄ := by
  unfold lex_closing_bracket
  step with field_context_eq state hs hcode as ⟨o, ho⟩
  cases o with
  | none =>
    exact close_eq state kind closing hs ho (hk.elim Or.inl (fun h => Or.inr (Or.inl h))) hroom hpos
  | some c =>
    obtain ⟨_, _, _, hst⟩ := ho
    have hkb : kind ≠ .Rbrace := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hcl : close_bracket (stack state) kind = none := by
      rw [hst]
      simp [close_bracket, hkb]
    rw [hcl]
    simp only [WP.spec_ok]
    rfl

theorem closing_brace_stack (state : Lexer compact) (hs : StackInv state)
    (hcode : text_mode (stack state) = none)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    lex_closing_brace state ⦃ r => Moves state (afterLex r)
      (match close_bracket (stack state) .Rbrace with
       | some rest => .ok (⟨.Rbrace, state.pos.val, state.pos.val + 1⟩, rest)
       | none => .error (.UnmatchedBracket state.pos.val)) ⦄ := by
  unfold lex_closing_brace
  step with field_context_eq state hs hcode as ⟨o, ho⟩
  cases o with
  | none => exact close_eq state .Rbrace 125#u8 hs ho (Or.inr (Or.inr ⟨rfl, rfl⟩)) hroom hpos
  | some c =>
    obtain ⟨ht, hpF, hd, hst⟩ := ho
    have hcl : close_bracket (stack state) .Rbrace = some ((stack state).drop 1) := by
      rw [hst]
      simp [close_bracket]
    rw [hcl]
    exact close_field_eq state c hs ht (by rw [hpF]; intro h; cases h) hd hroom hpos

theorem colon_field_moves (state st1 : Lexer compact) (c c' : Context) (v : alloc.vec.Vec Context)
    (hs : StackInv state) (ht : (live state).head? = some c) (hpF : c.part = .Field)
    (hd : c.depth = state.depth)
    (hc' : c' = { c with depth := c.depth, fields := c.fields, part := .Spec })
    (hE : Emitted state st1 ⟨.Colon, state.pos.val, state.pos.val + 1⟩)
    (g1 : st1.depth = state.depth) (g2 : st1.brackets = state.brackets)
    (g3 : st1.contexts = state.contexts) (g4 : st1.context_levels = state.context_levels)
    (hv1 : st1.context_levels.val ≤ v.val.length)
    (hv2 : (v.val.take st1.context_levels.val).reverse = c' :: (live st1).tail) :
    Moves state (.Ok { st1 with contexts := v })
      (.ok (⟨.Colon, state.pos.val, state.pos.val + 1⟩, .field .format_spec :: (stack state).drop 1)) := by
  subst hc'
  obtain ⟨cs, hL⟩ := live_cons state c ht
  obtain ⟨hct, _, _, _, _, _⟩ := top_ctx state hs c cs hL
  have hlive1 : live st1 = live state := by unfold live; rw [g3, g4]
  have hliveX : @live compact { st1 with contexts := v } =
      { c with depth := c.depth, fields := c.fields, part := .Spec } :: cs := by
    unfold live
    dsimp only
    rw [hv2, hlive1, hL]
    rfl
  have hf0 : c.fields.val ≠ 0 := fun h => by simp [hct.2.2.2.2 h] at hpF
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf0
  have hdv : c.depth.val = (state.brackets.val.take state.depth.val).length := by
    rw [bs_len state hs.1, hd]
  obtain ⟨hd0, h200, _, hl149, hcl, hch0, _⟩ := hs
  rw [hL] at hch0
  obtain ⟨_, hle', hcsF', hbr', hch'⟩ := hch0
  refine ⟨hE, ?_, ?_⟩
  · unfold stack
    dsimp only
    rw [hliveX, hL, g1, g2, build_top _ c cs hdv, build_top _ { c with depth := c.depth, fields := c.fields, part := .Spec } cs hdv]
    simp only [fieldsOf, hn, fieldOf, hpF, List.cons_append, List.drop_one, List.tail_cons]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [g1, g2]
      exact hd0
    · dsimp only
      rw [g1]
      exact h200
    · exact hv1
    · dsimp only
      rw [g4]
      exact hl149
    · dsimp only
      rw [g1, g2]
      exact hcl
    · rw [hliveX]
      dsimp only
      rw [g1, g2]
      exact ⟨⟨hct.1, hct.2.1, hct.2.2.1, by simp [hf0]⟩, hle', hcsF', hbr', hch'⟩
    · rw [hliveX]
      intro x hx _
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      dsimp only
      rw [g1]
      exact hd

end Proofs.Lexical.Stacks
