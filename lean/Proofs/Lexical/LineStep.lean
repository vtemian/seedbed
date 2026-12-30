import Proofs.Lexical.LineDispatch
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical Proofs.Lexical.Middles
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv live depth_stack text_context_eq lex_text_stack)

def code_rest (s : List Nat) (st : State) : Except LexError State :=
  (between_tokens s s.length st.pos).bind fun pos =>
    if pos < s.length then next_token s { st with pos := pos, at_line_start := false }
    else .ok { st with pos := pos, at_line_start := false }

theorem code_step_line (s : List Nat) (st : State) (h : st.at_line_start = true)
    (hj : implicit_joining st.stack = false) :
    code_step s st = (line_start s st).bind (code_rest s) := by
  unfold code_step code_rest
  simp only [h, hj, Bool.not_false, Bool.and_self, ↓reduceIte]
  rfl

theorem code_step_plain (s : List Nat) (st : State)
    (h : (st.at_line_start && !implicit_joining st.stack) = false) :
    code_step s st = code_rest s st := by
  unfold code_step code_rest
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem line_start_stack (s : List Nat) (st sp : State) (h : line_start s st = .ok sp) :
    sp.stack = st.stack := by
  unfold line_start at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
      rfl
    · split at h
      · cases h
      · cases h
        rfl

theorem room_of_inv (source : Slice U8) (state : Lexer compact) (hinv : Inv source state)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
    state.tokens.val.length + state.levels.val < Usize.max := by
  obtain ⟨_, hp, _, hc, _⟩ := hinv
  scalar_tac

theorem token_tail (source : Slice U8) (st : Lexer compact) (sp : State) (habs : abs st = sp)
    (hs : StackInv st) (hi : IndentInv st) (hcode : text_mode (stack st) = none)
    (hroom : st.tokens.val.length < Usize.max) (hsize : source.length + 3 ≤ Usize.max) :
    (if st.pos < Slice.len source then lex_token source st else ok (core.result.Result.Ok (), st))
      ⦃ r => Steps (afterLex r) (if sp.pos < (specSrc source).length then next_token (specSrc source) sp
        else .ok sp) ⦄ := by
  have hpos : sp.pos = st.pos.val := by rw [← habs]; rfl
  rw [hpos, specSrc_length]
  split
  next hlt =>
    have g : st.pos.val < source.length := by scalar_tac
    simp only [g, ↓reduceIte]
    rw [← habs]
    exact lex_token_eq source st hs hi hcode g hroom hsize
  next hge =>
    have g : ¬ st.pos.val < source.length := by scalar_tac
    simp only [g, ↓reduceIte, WP.spec_ok]
    exact ⟨habs, hs, hi⟩

theorem abs_pos (st : Lexer compact) (i : Usize) (h : st.at_line_start = false) :
    @abs compact { st with pos := i } = { abs st with pos := i.val, at_line_start := false } := by
  rw [show @abs compact { st with pos := i } =
      { abs st with pos := i.val, at_line_start := st.at_line_start }
    from rfl, h]

theorem lex_code_eq (source : Slice U8) (state : Lexer compact) (hinv : Inv source state)
    (hs : StackInv state) (hi : IndentInv state) (hcode : text_mode (stack state) = none)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
    lex_code source state ⦃ r => Steps (afterLex r) (code_step (specSrc source) (abs state)) ⦄ := by
  have hroom := room_of_inv source state hinv hsize
  have h3 : source.length + 3 ≤ Usize.max := by scalar_tac
  have hj : implicit_joining (abs state).stack = decide (0 < state.depth.val) := by
    rw [show (abs state).stack = stack state from rfl]
    simp only [implicit_joining, depth_stack state hs]
  have hals : (abs state).at_line_start = state.at_line_start := rfl
  unfold lex_code
  split
  next ha =>
    split
    next hd =>
      have hd' : state.depth.val = 0 := by rw [hd]; rfl
      rw [code_step_line _ _ (by rw [hals]; exact ha) (by rw [hj, hd']; rfl)]
      step with WP.spec_and (lex_line_start_spec source state hsize hinv)
        (lex_line_start_eq source state hs hi hroom) as ⟨r, val, hr1, hr2⟩
      step as ⟨cf, hcf⟩
      generalize hx : line_start (specSrc source) (abs state) = x at hr2 ⊢
      rcases r with _ | e
      · rw [cf_of_ok _ cf hcf]
        rcases x with e' | sp
        · exact hr2.elim
        obtain ⟨hab, hsv, hiv⟩ := hr2
        obtain ⟨hinv', -⟩ := hr1
        have hstack : stack val = stack state := by
          have h1 := line_start_stack _ _ _ hx
          rw [← hab] at h1
          exact h1
        have hroom' := room_of_inv source val hinv' hsize
        dsimp only
        simp only [Except.bind]
        rw [← hab]
        unfold code_rest
        rw [show (abs val).pos = val.pos.val from rfl]
        step with scan_blanks_eq source val.pos as ⟨r1, hr3⟩
        step as ⟨cf1, hcf1⟩
        rcases r1 with v | e1
        · rw [cf_of_ok _ cf1 hcf1]
          simp only [specEnd] at hr3
          rw [← hr3]
          dsimp only
          simp only [Except.bind]
          exact token_tail source { val with pos := v, at_line_start := false }
            { abs val with pos := v.val, at_line_start := false } rfl hsv hiv
            (by rw [show @stack compact { val with pos := v, at_line_start := false } = stack val from rfl,
              hstack]; exact hcode)
            (by scalar_tac) h3
        · rw [cf_of_err _ cf1 hcf1]
          simp only [specEnd] at hr3
          rw [← hr3]
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, afterLex, Steps, Except.bind]
      · rw [cf_of_err _ cf hcf]
        rcases x with e' | sp
        · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, afterLex, Steps, Except.bind]
          exact hr2
        · exact hr2.elim
    next hd =>
      have hd' : 0 < state.depth.val := by scalar_tac
      rw [code_step_plain _ _ (by rw [hals, hj]; simp [ha, hd'])]
      unfold code_rest
      rw [show (abs state).pos = state.pos.val from rfl]
      step with scan_blanks_eq source state.pos as ⟨r1, hr3⟩
      step as ⟨cf1, hcf1⟩
      rcases r1 with v | e1
      · rw [cf_of_ok _ cf1 hcf1]
        simp only [specEnd] at hr3
        rw [← hr3]
        dsimp only
        simp only [Except.bind]
        exact token_tail source { state with pos := v, at_line_start := false }
          { abs state with pos := v.val, at_line_start := false } rfl hs hi hcode
          (by scalar_tac) h3
      · rw [cf_of_err _ cf1 hcf1]
        simp only [specEnd] at hr3
        rw [← hr3]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, afterLex, Steps, Except.bind]
  next ha =>
    have ha' : state.at_line_start = false := by simpa using ha
    rw [code_step_plain _ _ (by rw [hals, ha']; rfl)]
    unfold code_rest
    rw [show (abs state).pos = state.pos.val from rfl]
    step with scan_blanks_eq source state.pos as ⟨r1, hr3⟩
    step as ⟨cf1, hcf1⟩
    rcases r1 with v | e1
    · rw [cf_of_ok _ cf1 hcf1]
      simp only [specEnd] at hr3
      rw [← hr3]
      dsimp only
      simp only [Except.bind]
      exact token_tail source { state with pos := v }
        { abs state with pos := v.val, at_line_start := false } (abs_pos state v ha') hs hi hcode
        (by scalar_tac) h3
    · rw [cf_of_err _ cf1 hcf1]
      simp only [specEnd] at hr3
      rw [← hr3]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, afterLex, Steps, Except.bind]

theorem middle_some (c : interpolated_string.Context) (h : c.part ≠ .Field) :
    ∃ m, middleOf c = some m := by
  unfold middleOf
  cases hc : c.part
  · exact ⟨_, rfl⟩
  · exact absurd hc h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem lex_step_eq (source : Slice U8) (state : Lexer compact) (hinv : Inv source state)
    (hs : StackInv state) (hi : IndentInv state)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hp : state.pos.val < source.length) :
    lex_step source state ⦃ r => Steps (afterLex r) (step (specSrc source) (abs state)) ⦄ := by
  have hroom := room_of_inv source state hinv hsize
  unfold lex_step step
  rw [show (abs state).stack = stack state from rfl, show (abs state).pos = state.pos.val from rfl]
  step with text_context_eq state hs as ⟨o, ho1, ho2⟩
  rcases o with _ | c
  · have hn : text_mode (stack state) = none := by rw [ho1]; rfl
    rw [hn]
    exact lex_code_eq source state hinv hs hi hn hsize
  · obtain ⟨ht, hpart, -⟩ := ho2 c rfl
    obtain ⟨m, hm⟩ := middle_some c hpart
    have hm' : text_mode (stack state) = some m := by rw [ho1]; exact hm
    rw [hm']
    dsimp only
    apply WP.spec_mono (lex_text_stack source state c m hs ht hm' (by scalar_tac) hp
      (by scalar_tac))
    intro r hr
    exact moves_steps state (afterLex r) _ hr hi

end Proofs.Lexical.Lines
