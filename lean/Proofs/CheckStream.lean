import Proofs.CheckBase
import Proofs.CheckMixed
import Proofs.CheckConv
import Proofs.CheckInt
import Proofs.CheckEscape
import Proofs.AsciiSource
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
      k ≠ .Exclamation ⦄ := by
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

theorem stream_length (t : token.Token) (run : check.Run) (bang : check.Bang)
    (skip : check.needs_check t.kind run bang = ok false) :
    check.stream_needed t run bang ⦃ b => b = false → t.kind = .Number →
      t.range.«end».val - t.range.start.val ≤ 4300 ⦄ := by
  simp only [check.stream_needed, skip, bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases t.kind <;> simp
  split
  · simp
  step as ⟨len, hlen⟩
  intro small
  have := max_int_digits
  simp at small
  scalar_tac

theorem stream_digits (source : Slice U8) (t : token.Token)
    (short : t.kind = .Number → t.range.«end».val - t.range.start.val ≤ 4300) :
    check.int_digits_step source t = ok (.Ok ()) := by
  obtain ⟨r, hr, h⟩ := stream_inputs (int_digits_step_eq source t)
  rw [hr]
  congr 1
  apply h.1.mpr
  by_cases hn : t.kind = .Number
  · have bound : ¬ 4300 <
        ((Spec.Check.bytesIn (parser.specSrc source) t.range.start.val t.range.«end».val).filter
          Spec.Check.isDigit).length := by
      apply Nat.not_lt_of_ge
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [Spec.Check.bytesIn, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (short hn)
    simp [intTok, parser.specTok, bound]
  · simp [intTok, parser.specTok, hn]

theorem needs_check_spec (source : Slice U8) (t : token.Token) (run : check.Run)
    (bang : check.Bang) (nest : check.Nest) :
    check.stream_needed t run bang ⦃ b => b = false →
      check.mixed_step source t run = ok (.Ok run) ∧
      check.conversion_step source t bang = ok (.Ok bang) ∧
      check.escape_token source t nest = ok (.Ok (), nest) ∧
      check.int_digits_step source t = ok (.Ok ()) ⦄ := by
  rcases run with ⟨op, bytes⟩
  rcases bang with ⟨wait, stop⟩
  obtain ⟨hot, hh, hb⟩ := stream_inputs (trivial_token t.kind ⟨op, bytes⟩ ⟨wait, stop⟩)
  cases hot
  case true => simp [check.stream_needed, hh]
  refine WP.spec_mono (stream_length t _ _ hh) ?_
  intro _ size skip
  obtain ⟨hop, hby, hwait, hs, hfs, hfm, hfe, hts, htm, hte, hx⟩ := hb rfl
  dsimp only at hop hby hwait
  subst op bytes wait
  obtain ⟨sig, hsig, _⟩ := stream_inputs (is_significant_eq t.kind)
  have hd := stream_digits source t (size skip)
  simp only [check.mixed_step, check.conversion_step, check.escape_token,
    check.is_bytes_literal, check.is_string_end, hsig, hd, skip_eq hs (kind_eq_String _),
    skip_eq hfs (kind_eq_FstringStart _), skip_eq hfm (kind_eq_FstringMiddle _),
    skip_eq hfe (kind_eq_FstringEnd _), skip_eq hts (kind_eq_TstringStart _),
    skip_eq htm (kind_eq_TstringMiddle _), skip_eq hte (kind_eq_TstringEnd _),
    skip_eq hx (kind_eq_Exclamation _), bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases sig <;> simp

open Spec.Check (FieldState fieldsBad fieldStep stackStep thirdField)

theorem field_step_clear (src : List Nat) (t : Spec.Tok) (s : FieldState) (st : List Bool)
    (ascii : ∀ i j, Spec.constantName src i j = false)
    (hp : s.pending = false) (hlen : s.bases.length = st.length)
    (hz : t.kind = .Equal → s.bases = []) :
    ∃ n, fieldStep src s t = some n ∧ n.pending = false ∧
      n.bases.length = (stackStep src st t).length := by
  have clear : (t.kind == .Equal && thirdField s) = false := by
    by_cases h : t.kind = .Equal
    · simp [thirdField, hz h]
    · simp [beq_eq_decide, h]
  simp only [fieldStep, hp, Bool.false_and, ascii, Bool.false_eq_true, ↓reduceIte, clear,
    stackStep, Bool.or_eq_true, beq_iff_eq]
  split
  next h => simp [h, hlen]
  split
  · exact ⟨_, rfl, rfl, congrArg Nat.succ hlen⟩
  split
  · exact ⟨_, rfl, rfl, by simp [hlen]⟩
  split
  · exact ⟨_, rfl, rfl, hlen⟩
  split <;> exact ⟨_, rfl, rfl, hlen⟩

def ClearFields (source : Slice U8) (tokens : Slice token.Token) (nest : check.Nest)
    (retry : Bool) (index : Usize) : Prop :=
  ¬ Spec.invalidField (parser.specSrc source) (sigToks tokens) ∨
  retry = false ∧ (∀ i j, Spec.constantName (parser.specSrc source) i j = false) ∧
  ∀ (s : FieldState) (st : List Bool), s.pending = false → s.bases.length = st.length →
    NestAbs nest st → nest.raws.val.length ≤ index.val →
    fieldsBad (parser.specSrc source) s (sigDrop tokens index.val) = false

theorem clear_cons (source : Slice U8) (tokens : Slice token.Token) (nest next : check.Nest)
    (retry flag : Bool) (index i : Usize) (t : token.Token) (hlt : index.val < tokens.length)
    (ht : Slice.index_usize tokens index = ok t) (hi : i.val = index.val + 1)
    (hz : flag = false → retry = false ∧ (t.kind = .Equal → nest.depth.val = 0))
    (he : check.escape_token source t nest = ok (.Ok (), next))
    (tail : ClearFields source tokens next flag i) :
    ClearFields source tokens nest retry index := by
  rcases tail with safe | ⟨off, ascii, tail⟩
  · exact .inl safe
  obtain ⟨prev, here⟩ := hz off
  refine .inr ⟨prev, ascii, ?_⟩
  intro s st hp hl inv bound
  have read := Slice.index_usize_spec tokens index hlt
  rw [ht, WP.spec_ok] at read
  rw [sigDrop_cons tokens index.val t (by scalar_tac) (by rw [read]), ← hi]
  have post := escape_token_eq source t nest st inv (by scalar_tac)
  rw [he, WP.spec_ok] at post
  have good : tokBad (parser.specSrc source) st (parser.specTok t) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨_, h⟩ := post.1 bad
    cases h
  obtain ⟨_, inv', bound'⟩ := post.2 good
  dsimp only at inv' bound'
  have done := fun n p l => tail n _ p l inv' (by scalar_tac)
  split
  · have empty : (parser.specTok t).kind = .Equal → s.bases = [] := by
      intro h
      apply List.length_eq_zero_iff.mp
      rw [hl, inv.2, here h]
      simp
    obtain ⟨n, hn, p, l⟩ := field_step_clear _ _ s st ascii hp hl empty
    rw [List.singleton_append, fieldsBad, hn]
    exact done n p l
  next hs =>
    rw [(nonsig_inert _ _ _ (Bool.eq_false_iff.mpr hs)).2] at done
    exact done s hp hl

theorem retry_fields_eq (retry : Bool) (k : token.TokenKind) (depth : Usize) :
    check.retry_fields retry k depth ⦃ b =>
      b = false → retry = false ∧ (k = .Equal → depth.val = 0) ⦄ := by
  have eq : token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Equal =
      ok (decide (k = .Equal)) := by
    cases k <;> simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
      token.TokenKind.read_discriminant]
  unfold check.retry_fields
  split
  · rw [eq, bind_ok, WP.spec_ok]
    intro off
    obtain ⟨prior, miss⟩ := Bool.or_eq_false_iff.mp off
    refine ⟨prior, ?_⟩
    intro hit
    simp [hit] at miss
  · rw [WP.spec_ok]
    exact fun off => ⟨off, fun _ => by scalar_tac⟩

theorem check_stream_loop_eq (source : Slice U8) (tokens : Slice token.Token)
    (mr cr er dr : core.result.Result Unit error.ParseError)
    (run : check.Run) (bang : check.Bang) (nest : check.Nest) (retry : Bool) (index : Usize)
    (hf : check.check_fields source tokens ⦃ r =>
      CheckResult (Spec.invalidField (parser.specSrc source) (sigToks tokens)) r ⦄)
    (hm : check.check_mixed_bytes_loop source tokens run index = ok mr)
    (hc : check.check_conversions_loop source tokens bang index = ok cr)
    (he : check.check_escapes_loop source tokens nest index = ok er)
    (hd : check.check_int_digits_loop source tokens index = ok dr) :
    check.check_stream_loop source tokens run bang nest retry index ⦃ r =>
      r = .Ok () → mr = .Ok () ∧ cr = .Ok () ∧ er = .Ok () ∧ dr = .Ok () ∧
        ClearFields source tokens nest retry index ⦄ := by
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
    obtain ⟨flag, hr, hz⟩ := stream_inputs (retry_fields_eq retry t.kind nest.depth)
    simp only [hr, bind_ok]
    obtain ⟨i, hi, hi'⟩ := stream_inputs (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    obtain ⟨b, hb, inert⟩ := stream_inputs (needs_check_spec source t run bang nest)
    simp only [hb, bind_ok]
    cases b
    · obtain ⟨h1, h2, h3, h4⟩ := inert rfl
      simp only [h1, h2, h3, h4, core.result.Result.Insts.CoreOpsTry.branch, hi, bind_ok]
        at hm hc he hd
      simp at he
      simp only [Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
      refine WP.spec_mono (check_stream_loop_eq source tokens mr cr er dr run bang nest
        flag i hf hm hc he hd) ?_
      intro r h ok
      obtain ⟨p, q, u, v, tail⟩ := h ok
      exact ⟨p, q, u, v, clear_cons source tokens nest nest retry flag index i t (by scalar_tac)
        ht hi' hz h3 tail⟩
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
              refine WP.spec_mono (check_stream_loop_eq source tokens mr cr er dr m c n
                flag i hf hm2 hc2 he2 hd2) ?_
              intro r h ok
              obtain ⟨p, q, u, v, tail⟩ := h ok
              exact ⟨p, q, u, v, clear_cons source tokens nest n retry flag index i t (by scalar_tac)
                ht hi' hz he1 tail⟩
  next hge =>
    simp only [hge, ↓reduceIte] at hm hc he hd
    split
    · simp [check.refuse]
    rename_i ready
    simp only [ready] at hc
    simp [← Result.ok_injective hm, ← Result.ok_injective hc, ← Result.ok_injective he,
      ← Result.ok_injective hd]
    have fallback : check.check_fields source tokens ⦃ r =>
        r = .Ok () → ClearFields source tokens nest retry index ⦄ := by
      refine WP.spec_mono hf ?_
      intro r h ok
      exact .inl (h.1.mp ok)
    split
    · exact fallback
    next skip =>
      step with ascii_source_eq source as ⟨ascii, ha⟩
      split
      next yes =>
        rw [WP.spec_ok]
        refine fun _ => .inr ⟨Bool.eq_false_iff.mpr skip, ha yes, ?_⟩
        intro _ _ _ _ _ _
        rw [sigDrop_end tokens index.val (by scalar_tac)]
        rfl
      exact fallback
termination_by tokens.length - index.val
decreasing_by all_goals scalar_decr_tac

end seedbed_python.checkpass
