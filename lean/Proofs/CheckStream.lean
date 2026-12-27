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
    (index : Usize) : Prop :=
  (∀ i j, Spec.constantName (parser.specSrc source) i j = false) →
  ∀ (s : FieldState) (st : List Bool), s.pending = false → s.bases.length = st.length →
    NestAbs nest st → nest.raws.val.length ≤ index.val →
    fieldsBad (parser.specSrc source) s (sigDrop tokens index.val) = false

theorem clear_cons (source : Slice U8) (tokens : Slice token.Token) (nest next : check.Nest)
    (index i : Usize) (t : token.Token) (hlt : index.val < tokens.length)
    (ht : Slice.index_usize tokens index = ok t) (hi : i.val = index.val + 1)
    (hz : t.kind = .Equal → nest.depth.val = 0)
    (he : check.escape_token source t nest = ok (.Ok (), next))
    (tail : ClearFields source tokens next i) : ClearFields source tokens nest index := by
  intro ascii s st hp hl inv bound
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
  have done := fun n p l => tail ascii n _ p l inv' (by scalar_tac)
  split
  · have empty : (parser.specTok t).kind = .Equal → s.bases = [] := by
      intro h
      apply List.length_eq_zero_iff.mp
      rw [hl, inv.2, hz h]
      simp
    obtain ⟨n, hn, p, l⟩ := field_step_clear _ _ s st ascii hp hl empty
    rw [List.singleton_append, fieldsBad, hn]
    exact done n p l
  next hs =>
    rw [(nonsig_inert _ _ _ (Bool.eq_false_iff.mpr hs)).2] at done
    exact done s hp hl

theorem retry_fields_eq (k : token.TokenKind) (depth : Usize) :
    check.retry_fields k depth ⦃ b => b = false → k = .Equal → depth.val = 0 ⦄ := by
  have eq : token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Equal =
      ok (decide (k = .Equal)) := by
    cases k <;> simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
      token.TokenKind.read_discriminant]
  simp only [check.retry_fields, eq, bind_ok, WP.spec_ok]
  intro hn he
  simp [he] at hn
  scalar_tac

theorem check_stream_loop_eq (source : Slice U8) (tokens : Slice token.Token)
    (mr cr er dr : core.result.Result Unit error.ParseError)
    (run : check.Run) (bang : check.Bang) (nest : check.Nest) (index : Usize)
    (hm : check.check_mixed_bytes_loop source tokens run index = ok mr)
    (hc : check.check_conversions_loop source tokens bang index = ok cr)
    (he : check.check_escapes_loop source tokens nest index = ok er)
    (hd : check.check_int_digits_loop source tokens index = ok dr) :
    check.check_stream_loop source tokens run bang nest index ⦃ r =>
      r = .Ok () → mr = .Ok () ∧ cr = .Ok () ∧ er = .Ok () ∧ dr = .Ok () ∧
        ClearFields source tokens nest index ⦄ := by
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
    obtain ⟨retry, hr, hz⟩ := stream_inputs (retry_fields_eq t.kind nest.depth)
    simp only [hr, bind_ok]
    cases retry
    case true => simp [check.refuse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, hi'⟩ := stream_inputs (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    obtain ⟨b, hb, inert⟩ := stream_inputs (needs_check_spec source t run bang nest)
    simp only [hb, bind_ok]
    cases b
    · obtain ⟨h1, h2, h3, h4⟩ := inert rfl
      simp only [h1, h2, h3, h4, core.result.Result.Insts.CoreOpsTry.branch, hi, bind_ok]
        at hm hc he hd
      simp at he
      simp only [Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
      refine WP.spec_mono (check_stream_loop_eq source tokens mr cr er dr run bang nest i hm hc he hd) ?_
      intro r h ok
      obtain ⟨p, q, u, v, tail⟩ := h ok
      exact ⟨p, q, u, v, clear_cons source tokens nest nest index i t (by scalar_tac)
        ht hi' (hz rfl) h3 tail⟩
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
              refine WP.spec_mono (check_stream_loop_eq source tokens mr cr er dr m c n i
                hm2 hc2 he2 hd2) ?_
              intro r h ok
              obtain ⟨p, q, u, v, tail⟩ := h ok
              exact ⟨p, q, u, v, clear_cons source tokens nest n index i t (by scalar_tac)
                ht hi' (hz rfl) he1 tail⟩
  next hge =>
    simp only [hge, ↓reduceIte] at hm hc he hd
    rw [hc, WP.spec_ok]
    refine fun h => ⟨(Result.ok_injective hm).symm, h, (Result.ok_injective he).symm,
      (Result.ok_injective hd).symm, ?_⟩
    intro _ _ _ _ _ _ _
    rw [sigDrop_end tokens index.val (by scalar_tac)]
    rfl
termination_by tokens.length - index.val
decreasing_by all_goals scalar_decr_tac

end seedbed_python.checkpass
