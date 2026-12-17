import Proofs.CheckBase
import Proofs.CheckMixed
import Proofs.CheckConv
import Proofs.CheckInt
import Proofs.CheckEscape
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem stream_bind {A B : Type} {m : Result A} {f : A → Result B} {y : B}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem stream_inputs {A : Type} {m : Result A} {p : A → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem trivial_token (k : token.TokenKind) (r : check.Run) (b : check.Bang) :
    check.needs_check k r b ⦃ hot => hot = false →
      r.«open» = false ∧ r.bytes = false ∧ b.waiting = false ∧
      k ≠ .String ∧ k ≠ .FstringStart ∧ k ≠ .FstringMiddle ∧ k ≠ .FstringEnd ∧
      k ≠ .TstringStart ∧ k ≠ .TstringMiddle ∧ k ≠ .TstringEnd ∧
      k ≠ .Number ∧ k ≠ .Exclamation ⦄ := by
  unfold check.needs_check
  split
  · simp
  split
  · simp
  split
  · simp
  cases k <;> simp_all

theorem skip_eq {a b : token.TokenKind} (h : a ≠ b)
    (he : token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a b ⦃ r => r = decide (a = b) ⦄) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a b = ok false := by
  obtain ⟨r, hr, rfl⟩ := stream_inputs he
  simpa [h] using hr

theorem needs_check_spec (source : Slice U8) (t : token.Token) (run : check.Run)
    (bang : check.Bang) (nest : check.Nest) :
    check.needs_check t.kind run bang ⦃ b => b = false →
      check.mixed_step source t run = ok (.Ok run) ∧
      check.conversion_step source t bang = ok (.Ok bang) ∧
      check.escape_token source t nest = ok (.Ok (), nest) ∧
      check.int_digits_step source t = ok (.Ok ()) ⦄ := by
  rcases run with ⟨op, bytes⟩
  rcases bang with ⟨wait, stop⟩
  refine WP.spec_mono (trivial_token t.kind ⟨op, bytes⟩ ⟨wait, stop⟩) ?_
  intro _ hb hf
  obtain ⟨hop, hby, hwait, hs, hfs, hfm, hfe, hts, htm, hte, hn, hx⟩ := hb hf
  dsimp only at hop hby hwait
  subst op bytes wait
  obtain ⟨sig, hsig, _⟩ := stream_inputs (is_significant_eq t.kind)
  obtain ⟨d, hd, rfl⟩ := stream_inputs (kind_ne_Number t.kind)
  rw [decide_eq_true hn] at hd
  simp only [check.mixed_step, check.conversion_step, check.escape_token, check.int_digits_step,
    check.is_bytes_literal, check.is_string_end, hsig, hd, skip_eq hs (kind_eq_String _),
    skip_eq hfs (kind_eq_FstringStart _), skip_eq hfm (kind_eq_FstringMiddle _),
    skip_eq hfe (kind_eq_FstringEnd _), skip_eq hts (kind_eq_TstringStart _),
    skip_eq htm (kind_eq_TstringMiddle _), skip_eq hte (kind_eq_TstringEnd _),
    skip_eq hx (kind_eq_Exclamation _), bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases sig <;> simp

theorem check_stream_loop_eq (source : Slice U8) (tokens : Slice token.Token)
    (mr cr er dr : core.result.Result Unit error.ParseError)
    (run : check.Run) (bang : check.Bang) (nest : check.Nest) (index : Usize)
    (hm : check.check_mixed_bytes_loop source tokens run index = ok mr)
    (hc : check.check_conversions_loop source tokens bang index = ok cr)
    (he : check.check_escapes_loop source tokens nest index = ok er)
    (hd : check.check_int_digits_loop source tokens index = ok dr) :
    check.check_stream_loop source tokens run bang nest index ⦃ r =>
      r = .Ok () → mr = .Ok () ∧ cr = .Ok () ∧ er = .Ok () ∧ dr = .Ok () ⦄ := by
  unfold check.check_mixed_bytes_loop at hm
  unfold check.check_conversions_loop at hc
  unfold check.check_escapes_loop at he
  unfold check.check_int_digits_loop at hd
  unfold check.check_stream_loop
  dsimp only at hm hc he hd ⊢
  split
  next hlt =>
    simp only [hlt, ↓reduceIte] at hm hc he hd
    obtain ⟨t, ht, hm⟩ := stream_bind hm
    simp only [ht, bind_ok] at hc he hd ⊢
    obtain ⟨i, hi, hi'⟩ := stream_inputs (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    obtain ⟨b, hb, inert⟩ := stream_inputs (needs_check_spec source t run bang nest)
    simp only [hb, bind_ok]
    cases b
    · obtain ⟨h1, h2, h3, h4⟩ := inert rfl
      simp only [h1, h2, h3, h4, core.result.Result.Insts.CoreOpsTry.branch, hi, bind_ok]
        at hm hc he hd
      simp at he
      simp only [Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
      exact check_stream_loop_eq source tokens mr cr er dr run bang nest i hm hc he hd
    · obtain ⟨m, hm1, hm2⟩ := stream_bind hm
      obtain ⟨c, hc1, hc2⟩ := stream_bind hc
      obtain ⟨⟨e, n⟩, he1, he2⟩ := stream_bind he
      obtain ⟨d, hd1, hd2⟩ := stream_bind hd
      simp only [↓reduceIte, hm1, hc1, he1, hd1, bind_ok]
      cases m with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok m =>
        cases c with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok c =>
          cases e with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          | Ok e =>
            cases d with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            | Ok d =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, hi, bind_ok] at hm2 hc2 he2 hd2 ⊢
              simp at he2 ⊢
              exact check_stream_loop_eq source tokens mr cr er dr m c n i hm2 hc2 he2 hd2
  next hge =>
    simp only [hge, ↓reduceIte] at hm hc he hd
    rw [hc, WP.spec_ok]
    exact fun h => ⟨(Result.ok_injective hm).symm, h, (Result.ok_injective he).symm,
      (Result.ok_injective hd).symm⟩
termination_by tokens.length - index.val
decreasing_by all_goals scalar_decr_tac

end seedbed_python.checkpass
