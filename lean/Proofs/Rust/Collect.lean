import Proofs.Rust.Stream
open Aeneas Aeneas.Std Result

namespace seedbed_rust.stream

open Spec.Rust

def specHeader (header : Usize × Usize) : Nat × Nat :=
  (header.1.val, header.2.val)

def specStep (pos : Usize) :
    core.result.Result (token.TokenKind × Usize) token.LexError → Except LexError Token
  | .Ok (kind, stop) => .ok ⟨token.specKind kind, pos.val, stop.val⟩
  | .Err e => .error (token.specError e)

@[step]
theorem stream_token_spec (src : Slice U8) (header : Usize × Usize) (pos : Usize)
    (hp : pos.val ≤ src.length) :
    stream_token src header pos ⦃ r =>
      specStep pos r = streamToken (specSource src) (specHeader header) pos.val ⦄ := by
  obtain ⟨a, b⟩ := header
  unfold specHeader
  dsimp only
  unfold stream_token streamToken
  simp
  split
  · simp [specStep, token.specKind]
  split
  · simp [specStep, token.specKind]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (_ | ⟨kind, stop⟩) | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, token.specScan,
      Option.map_none]
    have live : pos.val < src.length := by
      apply lt_of_le_of_ne hp
      intro atEnd
      have h : pos.val = (specSource src).length := by simp [specSource, atEnd]
      rw [h, scanInitial_eof] at he
      cases he
    step as ⟨c, hc⟩
    rw [← hc]
    rcases c with (_ | ⟨value, next⟩) | i
    · step as ⟨last, hl⟩
      simp [specStep, token.specError, token.specIssue, input.specCharacter, hl]
    · simp [specStep, token.specError, token.specIssue, input.specCharacter]
    · step as ⟨last, hl⟩
      simp [specStep, token.specError, token.specIssue, input.specCharacter, hl]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, token.specScan, specStep]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      token.specScan, specStep]

abbrev Tokens := alloc.vec.Vec token.Token
abbrev Output := core.result.Result Tokens token.LexError

def compact : Output → Except LexError (List (TokenKind × Nat))
  | .Err e => .error (token.specError e)
  | .Ok ts => .ok (ts.val.map token.specEntry)

def appendStream (ts : Tokens) :
    Except LexError (List Token) → Except LexError (List (TokenKind × Nat))
  | .error e => .error e
  | .ok rest => .ok (ts.val.map token.specEntry ++ rest.map fun t => (t.kind, t.stop))

private theorem boundedStep {src : Source} {header : Nat × Nat} {pos : Nat} {t : Token}
    (hh : header.1 ≤ header.2 ∧ header.2 ≤ src.length) (hp : pos ≤ src.length)
    (he : streamToken src header pos = .ok t) : t.stop ≤ src.length := by
  rcases Nat.eq_or_lt_of_le hp with rfl | live
  · rw [streamToken_eof hh] at he
    cases he
    exact Nat.le_refl _
  have h := streamToken_bounds hh live
  rw [he] at h
  exact h.2.2.1

theorem tokenize_initial_loop_spec (src : Slice U8) (header : Usize × Usize)
    (ts : Tokens) (pos remaining : Usize) (size : src.length ≤ 0xFFFF_FFFF)
    (hh : header.1.val ≤ header.2.val ∧ header.2.val ≤ src.length)
    (hp : pos.val ≤ src.length) (room : ts.val.length + remaining.val ≤ Usize.max) :
    tokenize_initial_loop src header ts pos remaining ⦃ r => compact r = appendStream ts
      (streamFrom (specSource src) (specHeader header) pos.val remaining.val) ⦄ := by
  unfold tokenize_initial_loop
  have hl : (specSource src).length = src.length := by simp [specSource]
  split
  next hz =>
    subst remaining
    rw [show (0#usize).val = 0 by rfl, streamFrom]
    simp [compact, appendStream, token.specError, token.specIssue]
  next hn =>
    have live : 0 < remaining.val := by scalar_tac
    rw [show remaining.val = remaining.val - 1 + 1 by scalar_tac, streamFrom]
    step with stream_token_spec src header pos hp as ⟨entry, he⟩
    rw [← he]
    rcases entry with ⟨kind, stop⟩ | e
    · have hstep : streamToken (specSource src) (specHeader header) pos.val =
          .ok ⟨token.specKind kind, pos.val, stop.val⟩ := he.symm
      have hstop : stop.val ≤ src.length := by
        rw [← hl]
        exact boundedStep (by simp [specHeader, hl, hh]) (hl.symm ▸ hp) hstep
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specStep]
      step as ⟨packed, ht⟩
      rw [packToken, ite_eq_left (Nat.le_trans hstop size)] at ht
      cases packed with
      | none => cases ht
      | some t =>
        have ht' := Option.some.inj ht
        have space : ts.val.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec ts t space as ⟨ys, more⟩
        split
        · have endPos : pos.val = (specSource src).length := by scalar_tac
          rw [ite_eq_left endPos]
          simp [compact, appendStream, more, ht']
        · rw [ite_eq_right (show pos.val ≠ (specSource src).length by scalar_tac)]
          step as ⟨left, hleft⟩
          have fit : ys.val.length + left.val ≤ Usize.max := by
            rw [more, List.length_append, List.length_singleton]
            scalar_tac
          apply WP.spec_mono (tokenize_initial_loop_spec src header ys stop left size hh hstop fit)
          intro r hr
          rw [hr, hleft]
          cases streamFrom (specSource src) (specHeader header) stop.val (remaining.val - 1) <;>
            simp [appendStream, more, ht', Except.map]
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specStep, compact, appendStream]
termination_by remaining.val
decreasing_by rw [hleft]; exact Nat.sub_lt live (by decide)

def specOutput (r : Output) : Except LexError (List Token) :=
  (compact r).map (expandTokens 0)

private theorem collect_spec (src : Slice U8) (header : Usize × Usize) (left : Usize)
    (size : src.length ≤ 0xFFFF_FFFF)
    (hh : header.1.val ≤ header.2.val ∧ header.2.val ≤ (specSource src).length) :
    tokenize_initial_loop src header (alloc.vec.Vec.new token.Token) 0#usize left ⦃ r =>
      specOutput r = streamFrom (specSource src) (specHeader header) 0 left.val ⦄ := by
  have room : (alloc.vec.Vec.new token.Token).val.length + left.val ≤ Usize.max := by
    change 0 + left.val ≤ Usize.max
    scalar_tac
  apply WP.spec_mono (tokenize_initial_loop_spec src header _ _ _ size
    (by simpa [specSource] using hh) (Nat.zero_le _) room)
  intro r hr
  have h := streamFrom_result (header := specHeader header) hh (Nat.zero_le _) left.val
  unfold specOutput
  rw [hr, show (0#usize).val = 0 by rfl]
  cases he : streamFrom (specSource src) (specHeader header) 0 left.val with
  | error _ => rfl
  | ok ts =>
    rw [he] at h
    exact congrArg Except.ok ((expandTokens_exact 0 ts).mpr h.1.joined)

@[step]
theorem tokenize_initial_spec (src : Slice U8) (limit : Usize) :
    tokenize_initial src limit ⦃ r =>
      specOutput r = tokenizeInitial (specSource src) Usize.max limit.val ⦄ := by
  unfold tokenize_initial tokenizeInitial
  have hl : (specSource src).length = src.length := by simp [specSource]
  step as ⟨r, ok, err⟩
  rw [U32.max_eq] at ok err
  by_cases size : src.length ≤ 0xFFFF_FFFF
  · obtain ⟨x, hx, _⟩ := ok (by simpa using size)
    rw [hx, ite_eq_right (show ¬(specSource src).length > 0xFFFF_FFFF by scalar_tac)]
    step as ⟨header, hp⟩
    rw [← hp]
    cases header with
    | Err i =>
      have hi := ((validateUtf8_error _ _).mp (sourcePrefix_error.mp hp.symm)).1
      step as ⟨stop, hs⟩
      simp [specOutput, compact, token.specError, token.specIssue, shebang.specPrefix, hs,
        Except.map]
    | Ok pair =>
      have hh := (sourcePrefix_bounds hp.symm).2
      simp only [shebang.specPrefix]
      step as ⟨cap, hc⟩
      have bound : cap.val = Usize.max / 32 := by simpa [core.num.Usize.MAX] using hc
      rw [← bound]
      split
      · rw [Nat.min_eq_left (show limit.val ≤ cap.val by scalar_tac), Std.bind_ok]
        exact collect_spec src pair limit size hh
      · rw [Nat.min_eq_right (show cap.val ≤ limit.val by scalar_tac), Std.bind_ok]
        exact collect_spec src pair cap size hh
  · have large := Nat.lt_of_not_ge size
    rw [err (by simpa using large), ite_eq_left (show (specSource src).length > 0xFFFF_FFFF by
      rw [hl]; exact large)]
    simp [specOutput, compact, token.specError, token.specIssue, hl, Except.map]

theorem tokenize_initial_result (src : Slice U8) (limit : Usize) :
    tokenize_initial src limit ⦃ r =>
      let bytes := specSource src
      let budget := min limit.val (Usize.max / 32)
      match r with
      | .Err e => StreamResult bytes.length 0 budget (.error (token.specError e))
      | .Ok ts =>
        let tokens := expandTokens 0 (ts.val.map token.specEntry)
        Partition bytes.length 0 tokens ∧ tokens.flatMap (Token.bytes bytes) = bytes ∧
          ts.val.length ≤ budget ⦄ := by
  apply WP.spec_mono (tokenize_initial_spec src limit)
  intro r hr
  have h := tokenizeInitial_result (specSource src) Usize.max limit.val
  rw [← hr] at h
  cases r with
  | Err _ => exact h
  | Ok ts =>
    change StreamResult _ _ _ (.ok (expandTokens 0 (ts.val.map token.specEntry))) at h
    exact ⟨h.1, by simpa using h.1.rebuild, by simpa [expandTokens_length] using h.2⟩

end seedbed_rust.stream
