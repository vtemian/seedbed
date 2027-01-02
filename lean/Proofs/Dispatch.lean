import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer

variable {compact : Bool}

def emitName (source : Slice U8) (state : Lexer compact) :
    Result (core.result.Result Unit error.LexError × Lexer compact) := do
  let r ← name.lex_name source state.pos
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let tk ← keywords.keyword source state.pos val
    let l ← emit state tk val
    ok (core.result.Result.Ok (), l)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame error.LexError) residual
    ok (r1, state)

def emitNumber (source : Slice U8) (state : Lexer compact) :
    Result (core.result.Result Unit error.LexError × Lexer compact) := do
  let r ← number.lex_number source state.pos
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let l ← emit state token.TokenKind.Number val
    ok (core.result.Result.Ok (), l)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame error.LexError) residual
    ok (r1, state)

theorem emitName_ascii (source : Slice U8) (state : Lexer compact) (byte : U8)
    (hi : Slice.index_usize source state.pos = ok byte)
    (hlo : byte < 128#u8) (hn : cursor.is_name_start byte = ok true) :
    emitName source state = (do
      let i ← state.pos + 1#usize
      let e ← name.scan_name source i
      let tk ← keywords.keyword source state.pos e
      let l ← emit state tk e
      ok (core.result.Result.Ok (), l)) := by
  simp only [emitName, name.lex_name, name.start_width, hi, bind_ok, hlo, ↓reduceIte, hn,
    core.convert.num.FromUsizeBool.from, show (1#usize) ≠ 0#usize by decide,
    Aeneas.Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch]

def dispatchOperator (source : Slice U8) (state : Lexer compact) :
    Result (core.result.Result Unit error.LexError × Lexer compact) := do
  let first ← Slice.index_usize source state.pos
  if first = 44#u8 then
    let e ← state.pos + 1#usize
    let s ← emit state .Comma e
    ok (.Ok (), s)
  else if first = 61#u8 then
    let i ← state.pos + 1#usize
    let second ← cursor.byte_at source i
    let (kind, width) ← with_equal second .Equal .EqEqual 1#usize
    let e ← state.pos + width
    let s ← emit state kind e
    ok (.Ok (), s)
  else lex_operator source state

private theorem dispatch_result {α : Type} {m : Result α} (h : m ⦃ _ => True ⦄) :
    ∃ a, m = ok a := by
  cases m with
  | ret a => exact ⟨a, rfl⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem dispatchOperator_eq (source : Slice U8) (state : Lexer compact)
    (hlt : state.pos.val < source.length) (hroom : state.pos.val + 2 ≤ Usize.max) :
    dispatchOperator source state = lex_operator source state := by
  obtain ⟨first, hi⟩ := dispatch_result (m := Slice.index_usize source state.pos) (by step*)
  obtain ⟨i, hi1⟩ := dispatch_result (m := state.pos + 1#usize) (by step*)
  obtain ⟨j, hi2⟩ := dispatch_result (m := state.pos + 2#usize) (by step*)
  obtain ⟨second, hs⟩ := dispatch_result (cursor.byte_at_spec source i)
  obtain ⟨third, ht⟩ := dispatch_result (cursor.byte_at_spec source j)
  by_cases hc : first = 44#uscalar
  · rw [hc] at hi
    have op : operator (44#uscalar) second third = ok (some (.Comma, 1#usize)) := rfl
    simp +decide only [dispatchOperator, lex_operator, hi, bind_ok, ↓reduceIte, hi1, hs, hi2, ht, op]
    change _ = (do
      let e ← state.pos + 1#usize
      let s ← emit state .Comma e
      ok (core.result.Result.Ok (), s))
    simp only [hi1, bind_tc_ok]
    rfl
  by_cases he : first = 61#uscalar
  · rw [he] at hi
    have op : operator (61#uscalar) second third = (do
        let p ← with_equal second .Equal .EqEqual 1#usize
        ok (some p)) := rfl
    simp +decide only [dispatchOperator, lex_operator, hi, bind_ok, ↓reduceIte, hi1, hs, hi2, ht,
      op, Aeneas.Std.bind_assoc]
  change first ≠ 44#u8 at hc
  change first ≠ 61#u8 at he
  simp only [dispatchOperator, hi, bind_ok, hc, he, ↓reduceIte]

def dispatchToken (source : Slice U8) (state : Lexer compact) (byte : U8) :
    Result (core.result.Result Unit error.LexError × Lexer compact) := do
  let n ← name.starts_name byte
  if n then
    let flag ← string.prefix_letter byte
    if flag != 0#u8 then
      let (q, pf) ← string.scan_prefix source state.pos
      let next ← cursor.byte_at source q
      let quoted ← string.is_quote next
      if quoted then lex_quoted source state q pf
      else emitName source state
    else emitName source state
  else
    let quote ← string.is_quote byte
    if quote then lex_quoted source state state.pos 0#u8
    else
      let num ← number.starts_number source state.pos
      if num then emitNumber source state
      else if byte = 35#u8 then
        let l ← lex_comment source state
        ok (core.result.Result.Ok (), l)
      else
        let line ← cursor.is_line_end byte
        if line then
          let l ← lex_newline source state
          ok (core.result.Result.Ok (), l)
        else dispatchOperator source state

private theorem ascii_start (byte : U8)
    (h : 97#u8 ≤ byte ∧ byte ≤ 122#u8 ∨ 65#u8 ≤ byte ∧ byte ≤ 90#u8 ∨ byte = 95#u8) :
    cursor.is_name_start byte = ok true := by
  rcases h with h | h | h
  · simp only [cursor.is_name_start, h.1, h.2, ↓reduceIte]
  · simp only [cursor.is_name_start, show ¬97#u8 ≤ byte by scalar_tac, h.1, h.2, ↓reduceIte]
  · subst byte
    rfl

private theorem digit_start (source : Slice U8) (state : Lexer compact) (byte : U8)
    (hi : Slice.index_usize source state.pos = ok byte)
    (h1 : 48#u8 ≤ byte) (h2 : byte ≤ 57#u8) :
    dispatchToken source state byte = emitNumber source state := by
  have hn : cursor.is_name_start byte = ok false := by
    unfold cursor.is_name_start
    repeat' split
    all_goals first | rfl | (exact absurd h2 (by decide)) | (exfalso; scalar_tac)
  simp only [dispatchToken, name.starts_name, show ¬byte ≥ 128#u8 by scalar_tac,
    hn, bind_ok, Bool.false_eq_true, ↓reduceIte, string.is_quote, show byte ≠ 39#u8 by scalar_tac,
    show byte ≠ 34#u8 by scalar_tac, decide_false, number.starts_number, hi, cursor.is_digit, h1, h2]

private theorem unicode_prefix (byte : U8) (hu : byte ≥ 128#u8) :
    string.prefix_letter byte = ok 0#u8 := by
  unfold string.prefix_letter
  split <;> first | rfl | exact absurd hu (by decide)

private theorem fallback (source : Slice U8) (state : Lexer compact) (byte : U8)
    (hi : Slice.index_usize source state.pos = ok byte)
    (hd : ¬(48#u8 ≤ byte ∧ byte ≤ 57#u8)) (h46 : byte ≠ 46#u8) (h35 : byte ≠ 35#u8)
    (h44 : byte ≠ 44#u8) (h61 : byte ≠ 61#u8)
    (h10 : byte ≠ 10#u8) (h13 : byte ≠ 13#u8) (h34 : byte ≠ 34#u8) (h39 : byte ≠ 39#u8)
    (h95 : byte ≠ 95#u8) (hl : ¬(97#u8 ≤ byte ∧ byte ≤ 122#u8))
    (hu : ¬(65#u8 ≤ byte ∧ byte ≤ 90#u8)) :
    dispatchToken source state byte = (do
      let n ← name.starts_name byte
      if n then emitName source state else lex_operator source state) := by
  by_cases h : byte ≥ 128#u8
  · simp only [dispatchToken, name.starts_name, h, ↓reduceIte, bind_ok, unicode_prefix byte h,
      bne_self_eq_false, Bool.false_eq_true]
  have hn : cursor.is_name_start byte = ok false := by
    unfold cursor.is_name_start
    repeat' split
    all_goals first | rfl | contradiction | (exfalso; scalar_tac)
  have hn' : cursor.is_digit byte = ok false := by
    unfold cursor.is_digit
    repeat' split
    all_goals first | rfl | (exfalso; scalar_tac)
  simp only [dispatchToken, name.starts_name, h, hn, bind_ok, Bool.false_eq_true, ↓reduceIte,
    string.is_quote, h39, h34, decide_false, number.starts_number, hi, hn', h46, h35,
    cursor.is_line_end, h10, h13, dispatchOperator, h44, h61]

private theorem ascii_dispatch (source : Slice U8) (state : Lexer compact) (byte : U8)
    (hi : Slice.index_usize source state.pos = ok byte)
    (h : 97#u8 ≤ byte ∧ byte ≤ 122#u8 ∨ 65#u8 ≤ byte ∧ byte ≤ 90#u8 ∨ byte = 95#u8) :
    dispatchToken source state byte = (do
      let action := do
        let i ← state.pos + 1#usize
        let e ← name.scan_name source i
        let tk ← keywords.keyword source state.pos e
        let l ← emit state tk e
        ok (core.result.Result.Ok (), l)
      let flag ← string.prefix_letter byte
      if flag != 0#u8 then
        let (q, pf) ← string.scan_prefix source state.pos
        let next ← cursor.byte_at source q
        let quoted ← string.is_quote next
        if quoted then lex_quoted source state q pf
        else action
      else action) := by
  have hn := ascii_start byte h
  simp only [dispatchToken, name.starts_name, show ¬byte ≥ 128#u8 by scalar_tac,
    hn, bind_ok, ↓reduceIte, emitName_ascii source state byte hi (by scalar_tac) hn]

private theorem if_range {α : Type} (a b c : U8) (x y : α) :
    (if a ≤ b then if b ≤ c then x else y else y) = (if a ≤ b ∧ b ≤ c then x else y) := by
  by_cases h : a ≤ b <;> simp [h]

theorem lex_token_step (source : Slice U8) (state : Lexer compact) (hlt : state.pos.val < source.length) :
    lex_token source state = (do
      let byte ← Slice.index_usize source state.pos
      dispatchToken source state byte) := by
  have hi : Slice.index_usize source state.pos = ok (source.val[state.pos.val]'(by scalar_tac)) := by
    unfold Slice.index_usize
    simp [show state.pos.val < source.val.length by scalar_tac]
  generalize he : source.val[state.pos.val]'(by scalar_tac) = byte at hi
  simp only [lex_token, hi, bind_ok]
  rw [if_range]
  split
  · next hd =>
    rw [ite_eq_right (by scalar_tac : ¬ byte = 46#u8), digit_start source state byte hi hd.1 hd.2]
    rfl
  next hd =>
    split
    case h_14 => exact (ascii_dispatch source state _ hi (Or.inr (Or.inr rfl))).symm
    case h_15 =>
      rw [if_range]
      split
      · exact (ascii_dispatch source state byte hi (Or.inl (by assumption))).symm
      · rw [if_range]
        split
        · exact (ascii_dispatch source state byte hi (Or.inr (Or.inl (by assumption)))).symm
        · symm
          apply fallback source state byte hi <;> assumption
    all_goals
      simp +decide only [dispatchToken, name.starts_name, cursor.is_name_start, bind_ok,
        string.is_quote, number.starts_number, hi, cursor.is_digit, cursor.is_line_end, ↓reduceIte,
        decide_false, decide_true, dispatchOperator, lex_operator]
    rfl

end seedbed_python.lexer
