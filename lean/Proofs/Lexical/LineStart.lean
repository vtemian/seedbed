import Proofs.Lexical.LineIndent
import Proofs.Tokenize
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv)

def dedentState (sp : State) (d : List Spec.Tok × List Column) : State :=
  { sp with indents := d.2, toks := sp.toks ++ d.1 }

theorem indents_length (st : Lexer compact) (hi : IndentInv st) :
    (indentsOf st).length = st.levels.val + 1 := by
  simp only [indentsOf, List.length_cons, List.length_map, List.length_reverse, List.length_take]
  have := hi.1
  scalar_tac

theorem levels_pos (st : Lexer compact) (hi : IndentInv st) (h : 0 < st.indent.tab_to_eight.val) :
    0 < st.levels.val := by
  rcases Nat.eq_zero_or_pos st.levels.val with h0 | h0
  · have g := hi.2.1
    simp only [indentsOf, h0, List.take_zero, List.reverse_nil, List.map_nil,
      List.getLast?_singleton, Option.some.injEq] at g
    have g2 : (colOf st.indent).tab_to_eight = 0 := by rw [g]; rfl
    simp only [colOf] at g2
    scalar_tac
  · exact h0

theorem indents_restore (st : Lexer compact) (l : Usize) (c : indentation.Column)
    (hl : l.val + 1 = st.levels.val) (hc : st.outer_indents.val[l.val]? = some c) :
    @indentsOf compact { st with indent := c, levels := l } = (indentsOf st).tail := by
  simp only [indentsOf, List.tail_cons]
  rw [← hl, List.take_add_one, hc]
  simp

theorem inv_tail (a : Column) (t : List Column) (ht : t ≠ [])
    (h1 : (a :: t).getLast? = some Column.zero) (h2 : ∀ c ∈ (a :: t).dropLast, 0 < c.tab_to_eight) :
    t.getLast? = some Column.zero ∧ ∀ c ∈ t.dropLast, 0 < c.tab_to_eight := by
  obtain ⟨b, u, rfl⟩ : ∃ b u, t = b :: u := by
    cases t with
    | nil => exact absurd rfl ht
    | cons b u => exact ⟨b, u, rfl⟩
  refine ⟨?_, fun c hc => h2 c ?_⟩
  · rw [List.getLast?_cons_cons] at h1
    exact h1
  · rw [List.dropLast_cons_cons]
    exact List.mem_cons_of_mem a hc

theorem restore_inv (st : Lexer compact) (l : Usize) (c : indentation.Column) (hi : IndentInv st)
    (hl : l.val + 1 = st.levels.val) (hc : st.outer_indents.val[l.val]? = some c) :
    @IndentInv compact { st with indent := c, levels := l } := by
  have hlen := indents_length st hi
  have heq := indents_restore st l c hl hc
  obtain ⟨h0, h1, h2⟩ := hi
  refine ⟨by simp only; scalar_tac, ?_⟩
  rw [heq]
  revert hlen h1 h2
  cases indentsOf st with
  | nil => intro hlen; simp at hlen
  | cons a t =>
    intro hlen h1 h2
    have ht : t ≠ [] := by
      intro h
      rw [h] at hlen
      simp only [List.length_cons, List.length_nil] at hlen
      scalar_tac
    exact inv_tail a t ht h1 h2

theorem lex_dedents_loop_eq (state : Lexer compact) (column : indentation.Column) (here : Usize)
    (hi : IndentInv state) (hroom : state.tokens.val.length + state.levels.val < Usize.max) :
    indentation.lex_dedents_loop state column here ⦃ r =>
      ∃ (c : indentation.Column) (o : alloc.vec.Vec indentation.Column) (l : Usize)
        (t : packed.PackedTokens),
      r = (state.pos, state.depth, state.at_line_start, state.line_has_token, c.tab_to_eight,
        c.tab_as_one, o, l, state.brackets, state.contexts, state.context_levels, t,
        column.tab_to_eight, column.tab_as_one) ∧
      @IndentInv compact { state with indent := c, outer_indents := o, levels := l, tokens := t } ∧
      @indentsOf compact { state with indent := c, outer_indents := o, levels := l, tokens := t } =
        (indentsOf state).dropWhile (larger (colOf column)) ∧
      specPacked t = specPacked state.tokens ++
        ((indentsOf state).takeWhile (larger (colOf column))).map
          fun _ => ⟨.Dedent, here.val, here.val⟩ ⦄ := by
  unfold indentation.lex_dedents_loop
  split
  next hgt =>
    have hpos : 0 < state.indent.tab_to_eight.val := by scalar_tac
    have hl0 := levels_pos state hi hpos
    have hp : larger (colOf column) (colOf state.indent) = true := by
      simp only [larger, colOf]
      scalar_tac
    step with restore_indent_spec state hl0 hi.1 as ⟨st1, l, c, hl, hc, hst1⟩
    subst hst1
    step as ⟨st2, v, hv, hst2⟩
    subst hst2
    have hinv : @IndentInv compact { state with indent := c, levels := l, tokens := v } :=
      restore_inv state l c hi hl hc
    have hind : @indentsOf compact { state with indent := c, levels := l, tokens := v } =
        (indentsOf state).tail := indents_restore state l c hl hc
    apply WP.spec_mono (lex_dedents_loop_eq { state with indent := c, levels := l, tokens := v }
      column here hinv (by simp only [hv, List.length_append, List.length_singleton]; scalar_tac))
    intro r hr
    obtain ⟨c2, o2, l2, t2, e, g1, g2, g3⟩ := hr
    refine ⟨c2, o2, l2, t2, e, g1, ?_, ?_⟩
    · rw [g2, hind]
      have hcons : indentsOf state = colOf state.indent :: (indentsOf state).tail := rfl
      conv => rhs; rw [hcons]
      rw [List.dropWhile_cons_of_pos hp]
    · rw [g3, hind]
      have hcons : indentsOf state = colOf state.indent :: (indentsOf state).tail := rfl
      conv => rhs; rw [hcons]
      rw [List.takeWhile_cons_of_pos hp]
      simp only [specPacked, hv, List.map_append, List.map_cons, List.map_nil, specTok,
        List.append_assoc, List.singleton_append]
  next hle =>
    have hp : larger (colOf column) (colOf state.indent) = false := by
      simp only [larger, colOf]
      exact decide_eq_false (by scalar_tac)
    simp only [WP.spec_ok]
    refine ⟨state.indent, state.outer_indents, state.levels, state.tokens, rfl, hi, ?_, ?_⟩
    · have hcons : indentsOf state = colOf state.indent :: (indentsOf state).tail := rfl
      conv => rhs; rw [hcons]
      rw [List.dropWhile_cons_of_neg (by simp only [hp, Bool.false_eq_true, not_false_eq_true])]
      rfl
    · have hcons : indentsOf state = colOf state.indent :: (indentsOf state).tail := rfl
      conv => rhs; rw [hcons]
      rw [List.takeWhile_cons_of_neg (by simp only [hp, Bool.false_eq_true, not_false_eq_true])]
      simp
termination_by state.levels.val
decreasing_by scalar_decr_tac

theorem usize_bne (a b : Usize) : (a != b) = (a.val != b.val) := by
  by_cases h : a.val = b.val
  · have h' : a = b := UScalar.eq_of_val_eq h
    rw [h']
    simp
  · rw [bne_iff_ne.mpr (fun g => h (by rw [g])), bne_iff_ne.mpr h]

theorem lex_dedents_eq (state : Lexer compact) (column : indentation.Column) (here : Usize)
    (hs : StackInv state) (hi : IndentInv state)
    (hroom : state.tokens.val.length + state.levels.val < Usize.max) :
    indentation.lex_dedents state column here ⦃ r =>
      Steps (afterLex r) ((dedent (indentsOf state) (colOf column) here.val).map (dedentState (abs state))) ⦄ := by
  unfold indentation.lex_dedents
  step with lex_dedents_loop_eq state column here hi hroom as
    ⟨i, i1, b, b1, i2, i3, v, i4, v1, v2, i5, v3, i6, i7, c, o, l, t, e1, e2, e3, e4, e5, e6, e7, e8,
      e9, e10, e11, e12, e13, e14, h1, h2, h3⟩
  subst i i1 b b1 i2 i3 v i4 v1 v2 i5 v3 i6 i7
  have hd : (indentsOf state).dropWhile (larger (colOf column)) =
      colOf c :: (o.val.take l.val).reverse.map colOf := by rw [← h2]; rfl
  unfold dedent
  rw [hd]
  simp only [usize_bne, colOf]
  split
  next hne =>
    simp only [hne, ↓reduceIte, Except.map, WP.spec_ok, afterLex, Steps, specErr]
  next hne =>
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split
    next hne2 =>
      simp only [hne2, ↓reduceIte, Except.map, WP.spec_ok, afterLex, Steps, specErr]
    next hne2 =>
      simp only [hne2, Bool.false_eq_true, ↓reduceIte, Except.map, WP.spec_ok, afterLex, Steps]
      refine ⟨?_, hs, h1⟩
      simp only [abs, dedentState, h3]
      rfl

theorem zero_split (l : List Column) (h : ∀ c ∈ l, 0 < c.tab_to_eight) :
    (l ++ [Column.zero]).takeWhile (larger Column.zero) = l ∧
    (l ++ [Column.zero]).dropWhile (larger Column.zero) = [Column.zero] ∧
    (l ++ [Column.zero]).filter (fun c => 0 < c.tab_to_eight) = l := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a t ih =>
    have h0 : 0 < a.tab_to_eight := h a List.mem_cons_self
    have ha : larger Column.zero a = true := by
      simp only [larger, Column.zero]
      exact decide_eq_true h0
    obtain ⟨i1, i2, i3⟩ := ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    refine ⟨?_, ?_, ?_⟩
    · rw [List.cons_append, List.takeWhile_cons_of_pos ha, i1]
    · rw [List.cons_append, List.dropWhile_cons_of_pos ha, i2]
    · simp only [List.cons_append, List.filter_cons, h0, decide_true, ↓reduceIte, i3]

theorem dedent_zero (st : Lexer compact) (hi : IndentInv st) (n : Nat) :
    dedent (indentsOf st) Column.zero n = .ok (dedents_at_end (indentsOf st) n, [Column.zero]) := by
  obtain ⟨_, h1, h2⟩ := hi
  have hsplit : indentsOf st = (indentsOf st).dropLast ++ [Column.zero] :=
    (List.dropLast_append_getLast? Column.zero h1).symm
  generalize (indentsOf st).dropLast = l at hsplit h2
  rw [hsplit]
  obtain ⟨i1, i2, i3⟩ := zero_split l h2
  unfold dedent dedents_at_end
  rw [i1, i2, i3]
  rfl

theorem lex_dedents_zero (state : Lexer compact) (column : indentation.Column) (here : Usize)
    (hz : colOf column = Column.zero) (hs : StackInv state) (hi : IndentInv state)
    (hroom : state.tokens.val.length + state.levels.val < Usize.max) :
    indentation.lex_dedents state column here ⦃ r => Steps (afterLex r)
      (.ok { abs state with indents := [Column.zero],
                            toks := (abs state).toks ++ dedents_at_end (indentsOf state) here.val }) ⦄ := by
  apply WP.spec_mono (lex_dedents_eq state column here hs hi hroom)
  intro r hr
  rw [hz, dedent_zero state hi] at hr
  exact hr

theorem save_indent_eq (state : Lexer compact) (h : state.levels.val ≤ state.outer_indents.val.length)
    (hm : state.levels.val < 99) :
    indentation.save_indent state ⦃ st => ∃ (v : alloc.vec.Vec indentation.Column) (l : Usize),
      l.val = state.levels.val + 1 ∧ l.val ≤ v.val.length ∧
      v.val.take l.val = state.outer_indents.val.take state.levels.val ++ [state.indent] ∧
      st = { state with outer_indents := v, levels := l } ⦄ := by
  unfold indentation.save_indent
  dsimp only
  split
  next hlt =>
    step as ⟨x, hx, hback⟩
    rcases x with ⟨x1, back⟩
    simp only at hx hback
    subst hback
    step as ⟨l, hl⟩
    refine ⟨_, l, hl, ?_, ?_, rfl⟩
    · simp
      scalar_tac
    · rw [hl, alloc.vec.Vec.set_val_eq, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
        List.getElem?_set_self (by scalar_tac)]
      rfl
  next hge =>
    step as ⟨v, hv⟩
    step as ⟨l, hl⟩
    refine ⟨v, l, hl, ?_, ?_, rfl⟩
    · rw [hv]
      simp
      scalar_tac
    · have he : state.levels.val = state.outer_indents.val.length := by scalar_tac
      rw [hv, hl, he]
      simp

theorem lex_indent_eq (state : Lexer compact) (column : indentation.Column) (start e : Usize)
    (hs : StackInv state) (hi : IndentInv state) (hroom : state.tokens.val.length < Usize.max)
    (hc : 0 < column.tab_to_eight.val) :
    indentation.lex_indent state column start e ⦃ r => Steps (afterLex r)
      (if MAXINDENT ≤ (indentsOf state).length then .error (.TooManyIndentLevels e.val)
       else if (colOf column).tab_as_one ≤ (colOf state.indent).tab_as_one then
         .error (.InconsistentTabs e.val)
       else .ok { abs state with pos := e.val, indents := colOf column :: indentsOf state,
                                 toks := (abs state).toks ++ [⟨.Indent, start.val, e.val⟩] }) ⦄ := by
  have hlen := indents_length state hi
  unfold indentation.lex_indent
  simp only [indentation.MAX_LEVELS]
  split
  next hmax =>
    have g : MAXINDENT ≤ (indentsOf state).length := by
      rw [hlen]
      simp only [MAXINDENT]
      scalar_tac
    simp only [g, ↓reduceIte, WP.spec_ok, afterLex, Steps, specErr]
  next hmax =>
    have g : ¬ MAXINDENT ≤ (indentsOf state).length := by
      rw [hlen]
      simp only [MAXINDENT]
      scalar_tac
    simp only [g, ↓reduceIte]
    split
    next htab =>
      have g2 : (colOf column).tab_as_one ≤ (colOf state.indent).tab_as_one := by
        simp only [colOf]
        scalar_tac
      simp only [g2, ↓reduceIte, WP.spec_ok, afterLex, Steps, specErr]
    next htab =>
      have g2 : ¬ (colOf column).tab_as_one ≤ (colOf state.indent).tab_as_one := by
        simp only [colOf]
        scalar_tac
      simp only [g2, ↓reduceIte]
      have hm : state.levels.val < 99 := by scalar_tac
      step with save_indent_eq state hi.1 hm as ⟨st1, v, l, hl, hlv, htake, hst1⟩
      subst hst1
      step as ⟨st2, tv, htv, hst2⟩
      subst hst2
      simp only [afterLex, Steps]
      have hind : @indentsOf compact
          { state with outer_indents := v, levels := l, pos := e, indent := column, tokens := tv } =
          colOf column :: indentsOf state := by
        simp only [indentsOf, htake, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons]
      refine ⟨?_, hs, ⟨hlv, ?_, ?_⟩⟩
      · simp only [abs, hind, specPacked, htv, List.map_append, List.map_cons, List.map_nil, specTok]
        rfl
      · rw [hind]
        rw [List.getLast?_cons, hi.2.1]
        rfl
      · rw [hind]
        intro c hcm
        cases hrest : indentsOf state with
        | nil => exact absurd hrest (List.cons_ne_nil _ _)
        | cons a u =>
          rw [hrest, List.dropLast_cons_cons] at hcm
          rcases List.mem_cons.1 hcm with h0 | h0
          · rw [h0]
            exact hc
          · exact hi.2.2 c (by rw [hrest]; exact h0)

theorem line_start_ok (s : List Nat) (st : State) (l : Leading)
    (h : leading_whitespace s s.length ⟨st.pos, st.pos, Column.zero, 0⟩ = .ok l) :
    line_start s st = if blank_lines s l.stop then .ok { st with pos := l.stop }
      else (indentation st.indents l).map fun d =>
        { st with pos := l.stop, indents := d.2, toks := st.toks ++ d.1 } := by
  unfold line_start
  rw [h]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  split
  · rfl
  · cases indentation st.indents l <;> rfl

theorem line_start_err (s : List Nat) (st : State) (x : LexError)
    (h : leading_whitespace s s.length ⟨st.pos, st.pos, Column.zero, 0⟩ = .error x) :
    line_start s st = .error x := by
  unfold line_start
  rw [h]
  rfl

theorem indentation_of (state : Lexer compact) (l : Leading) :
    indentation (indentsOf state) l =
      if larger (colOf state.indent) (indentation_level l) then
        (if MAXINDENT ≤ (indentsOf state).length then .error (.TooManyIndentLevels l.stop)
         else if (indentation_level l).tab_as_one ≤ (colOf state.indent).tab_as_one then
           .error (.InconsistentTabs l.stop)
         else .ok ([⟨.Indent, l.line, l.stop⟩], indentation_level l :: indentsOf state))
      else dedent (indentsOf state) (indentation_level l) l.stop := rfl

theorem lex_line_start_eq (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hi : IndentInv state) (hroom : state.tokens.val.length + state.levels.val < Usize.max) :
    indentation.lex_line_start source state ⦃ r =>
      Steps (afterLex r) (line_start (specSrc source) (abs state)) ⦄ := by
  unfold indentation.lex_line_start
  step with scan_indentation_eq source state.pos as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with sc | x
  · rw [cf_of_ok _ cf hcf]
    simp only [leadRes] at hr
    have hr' : leading_whitespace (specSrc source) (specSrc source).length
        ⟨(abs state).pos, (abs state).pos, Column.zero, 0⟩ = .ok (leadOf sc) := hr.symm
    rw [line_start_ok _ _ _ hr']
    have hstop : (leadOf sc).stop = sc.«end».val := rfl
    rw [hstop]
    step with cursor.byte_at_eq_spec as ⟨next, hnext⟩
    have hnv : next.val = (specSrc source).getD sc.«end».val 0 := by rw [hnext, getD_val]
    split
    next hge =>
      rw [blank_past _ _ (by rw [specSrc_length]; scalar_tac)]
      simp only [↓reduceIte, WP.spec_ok, afterLex, Steps]
      exact ⟨rfl, hs, hi⟩
    next hge =>
      have hlt : sc.«end».val < (specSrc source).length := by rw [specSrc_length]; scalar_tac
      rw [blank_at _ _ hlt, ← hnv]
      step with cursor.is_line_end_val as ⟨b, hb⟩
      have hb' : b = line_end next.val := Bool.eq_iff_iff.2 (hb.trans (line_end_of next _ rfl))
      subst hb'
      split
      next hle =>
        simp only [hle, Bool.true_or, ↓reduceIte, WP.spec_ok, afterLex, Steps]
        exact ⟨rfl, hs, hi⟩
      next hle =>
        simp only [hle, Bool.false_or]
        split
        next h35 =>
          have g : (next.val == 35) = true := by rw [h35]; rfl
          simp only [g, ↓reduceIte, WP.spec_ok, afterLex, Steps]
          exact ⟨rfl, hs, hi⟩
        next h35 =>
          have g : (next.val == 35) = false := by
            cases hq : next.val == 35
            · rfl
            · exact absurd (UScalar.eq_of_val_eq (beq_iff_eq.1 hq)) h35
          simp only [g, Bool.false_eq_true, ↓reduceIte]
          step with final_column_eq as ⟨col, hcol⟩
          have hai : (abs state).indents = indentsOf state := rfl
          rw [hai, indentation_of, ← hcol]
          split
          next hgt =>
            have g2 : larger (colOf state.indent) (colOf col) = true := by
              simp only [larger, colOf]
              scalar_tac
            simp only [g2, ↓reduceIte]
            apply WP.spec_mono (lex_indent_eq state col sc.line sc.«end» hs hi (by scalar_tac)
              (by scalar_tac))
            intro r hr2
            by_cases c1 : MAXINDENT ≤ (indentsOf state).length
            · simp only [c1, ↓reduceIte] at hr2 ⊢
              exact hr2
            · by_cases c2 : (colOf col).tab_as_one ≤ (colOf state.indent).tab_as_one
              · simp only [c1, c2, ↓reduceIte] at hr2 ⊢
                exact hr2
              · simp only [c1, c2, ↓reduceIte] at hr2 ⊢
                exact hr2
          next hgt =>
            have g2 : larger (colOf state.indent) (colOf col) = false := by
              simp only [larger, colOf]
              exact decide_eq_false (by scalar_tac)
            simp only [g2, Bool.false_eq_true, ↓reduceIte]
            exact lex_dedents_eq { state with pos := sc.«end» } col sc.«end» hs hi hroom
  · rw [cf_of_err _ cf hcf]
    simp only [leadRes] at hr
    have hr' : leading_whitespace (specSrc source) (specSrc source).length
        ⟨(abs state).pos, (abs state).pos, Column.zero, 0⟩ = .error (specErr x) := hr.symm
    rw [line_start_err _ _ _ hr']
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, afterLex, Steps]

end Proofs.Lexical.Lines
