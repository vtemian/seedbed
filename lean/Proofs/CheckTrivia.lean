import Proofs.CheckedFileChain
import Proofs.Parser.FileRust
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

private abbrev Reply := Result (core.result.Result Unit error.ParseError)

private structure ReadStep (xs : Slice token.Token) (i : Usize) (t : token.Token)
    (next : Usize) : Prop where
  inside : i < Slice.len xs
  get : Slice.index_usize xs i = ok t
  advance : i + 1#usize = ok next

private theorem read_step {xs : Slice token.Token} {i : Usize} (h : i < Slice.len xs) :
    ∃ t next, ReadStep xs i t next ∧ xs.val.drop i.val = t :: xs.val.drop next.val ∧
      next.val = i.val + 1 := by
  obtain ⟨t, ht, he⟩ := stream_inputs (Slice.index_usize_spec xs i (by scalar_tac))
  obtain ⟨j, hj, hj'⟩ := stream_inputs (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  refine ⟨t, j, ⟨h, ht, hj⟩, ?_, hj'⟩
  rw [List.drop_eq_getElem_cons (by scalar_tac : i.val < xs.val.length), ← he, hj']
  rfl

private theorem filtered_loop {S : Type} (loop : Slice token.Token → S → Usize → Reply)
    (done : ∀ xs ys i j, ¬ i < Slice.len xs → ¬ j < Slice.len ys →
      ∀ s, loop xs s i = loop ys s j)
    (skip : ∀ xs i t k, ReadStep xs i t k → parser.Significant t = false →
      ∀ s, loop xs s i = loop xs s k)
    (pair : ∀ xs ys i j t k l, ReadStep xs i t k → ReadStep ys j t l →
      (∀ s, loop xs s k = loop ys s l) → ∀ s, loop xs s i = loop ys s j)
    (xs ys : Slice token.Token) (i j : Usize)
    (h : (xs.val.drop i.val).filter parser.Significant = ys.val.drop j.val) :
    ∀ s, loop xs s i = loop ys s j := by
  by_cases hx : i < Slice.len xs
  · obtain ⟨t, k, hk, dx, step⟩ := read_step hx
    rw [dx, List.filter_cons] at h
    cases ht : parser.Significant t with
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      intro s
      rw [skip xs i t k hk ht s]
      exact filtered_loop loop done skip pair xs ys k j h s
    | true =>
      simp only [ht, ↓reduceIte] at h
      by_cases hy : j < Slice.len ys
      · obtain ⟨u, l, hl, dy, _⟩ := read_step hy
        rw [dy, List.cons.injEq] at h
        obtain ⟨rfl, tail⟩ := h
        exact pair xs ys i j t k l hk hl (filtered_loop loop done skip pair xs ys k l tail)
      · rw [List.drop_eq_nil_of_le (by scalar_tac : ys.val.length ≤ j.val)] at h
        cases h
  · apply done xs ys i j hx
    intro hy
    obtain ⟨u, l, _, dy, _⟩ := read_step hy
    rw [List.drop_eq_nil_of_le (by scalar_tac : xs.val.length ≤ i.val), List.filter_nil, dy] at h
    cases h
termination_by xs.length - i.val
decreasing_by all_goals scalar_tac

private theorem skip_kind (t : token.Token) (ht : parser.Significant t = false) :
    check.is_significant t.kind = ok false := by
  obtain ⟨b, hb, he⟩ := stream_inputs (is_significant_eq t.kind)
  have h : b = false := he.trans ht
  rw [hb, h]

private theorem skip_escape (source : Slice U8) (t : token.Token) (s : check.Nest)
    (ht : parser.Significant t = false) :
    check.escape_token source t s = ok (.Ok (), s) := by
  have hk : t.kind = .Comment ∨ t.kind = .NonLogicalNewline ∨ t.kind = .ByteOrderMark := by
    simp only [parser.Significant, parser.specTok, Spec.isSignificant] at ht
    cases hh : t.kind <;> simp_all
  rcases hk with hk | hk | hk <;>
    simp [check.escape_token, hk, token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
      token.TokenKind.read_discriminant]

private theorem must_retry (source : Slice U8) (tokens : Slice token.Token)
    (bad : TokenBad (parser.specSrc source) (sigToks tokens)) :
    ∃ e, check.check_stream source tokens = ok (.Err e) := by
  obtain ⟨r, hr, h⟩ := stream_inputs (check_stream_correct source tokens)
  cases r with
  | Ok u => cases u; exact (not_or.mpr (h rfl) bad).elim
  | Err e => exact ⟨e, hr⟩

variable (source : Slice U8) (xs ys : Slice token.Token)
    (h : xs.val.filter parser.Significant = ys.val)

include h

private theorem mixed_filtered :
    check.check_mixed_bytes source xs = check.check_mixed_bytes source ys := by
  refine filtered_loop (check.check_mixed_bytes_loop source) ?_ ?_ ?_
    xs ys 0#usize 0#usize (by simpa using h) ⟨false, false⟩
  · intro a b i j ha hb s
    unfold check.check_mixed_bytes_loop
    simp only [ha, hb, ↓reduceIte]
  · intro a i t k ha ht s
    conv =>
      lhs
      unfold check.check_mixed_bytes_loop
    simp only [ha.inside, ha.get, ha.advance, check.mixed_step, skip_kind t ht,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · intro a b i j t k l ha hb tail s
    unfold check.check_mixed_bytes_loop
    simp only [ha.inside, hb.inside, ha.get, hb.get, ha.advance, hb.advance, bind_ok,
      ↓reduceIte, tail]

private theorem conversions_filtered :
    check.check_conversions source xs = check.check_conversions source ys := by
  refine filtered_loop (check.check_conversions_loop source) ?_ ?_ ?_
    xs ys 0#usize 0#usize (by simpa using h) ⟨false, 0#usize⟩
  · intro a b i j ha hb s
    unfold check.check_conversions_loop
    simp only [ha, hb, ↓reduceIte]
  · intro a i t k ha ht s
    conv =>
      lhs
      unfold check.check_conversions_loop
    simp only [ha.inside, ha.get, ha.advance, check.conversion_step, skip_kind t ht,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · intro a b i j t k l ha hb tail s
    unfold check.check_conversions_loop
    simp only [ha.inside, hb.inside, ha.get, hb.get, ha.advance, hb.advance, bind_ok,
      ↓reduceIte, tail]

private theorem escapes_filtered :
    check.check_escapes source xs = check.check_escapes source ys := by
  refine filtered_loop (check.check_escapes_loop source) ?_ ?_ ?_
    xs ys 0#usize 0#usize (by simpa using h) ⟨alloc.vec.Vec.new Bool, 0#usize⟩
  · intro a b i j ha hb s
    unfold check.check_escapes_loop
    simp only [ha, hb, ↓reduceIte]
  · intro a i t k ha ht s
    conv =>
      lhs
      unfold check.check_escapes_loop
    simp [ha.inside, ha.get, ha.advance, skip_escape source t s ht,
      core.result.Result.Insts.CoreOpsTry.branch]
  · intro a b i j t k l ha hb tail s
    unfold check.check_escapes_loop
    simp only [ha.inside, hb.inside, ha.get, hb.get, ha.advance, hb.advance, bind_ok,
      ↓reduceIte, tail]

private theorem digits_filtered :
    check.check_int_digits source xs = check.check_int_digits source ys := by
  refine filtered_loop (fun ts (_ : Unit) => check.check_int_digits_loop source ts)
    ?_ ?_ ?_ xs ys 0#usize 0#usize (by simpa using h) ()
  · intro a b i j ha hb s
    unfold check.check_int_digits_loop
    simp only [ha, hb, ↓reduceIte]
  · intro a i t k ha ht s
    have hd := stream_digits source t (fun hn => by
      simp [parser.Significant, parser.specTok, Spec.isSignificant, hn] at ht)
    conv =>
      lhs
      unfold check.check_int_digits_loop
    simp only [ha.inside, ha.get, ha.advance, hd, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, ↓reduceIte]
  · intro a b i j t k l ha hb tail s
    unfold check.check_int_digits_loop
    simp only [ha.inside, hb.inside, ha.get, hb.get, ha.advance, hb.advance, bind_ok,
      ↓reduceIte, tail ()]

private theorem fields_filtered :
    check.check_fields source xs = check.check_fields source ys := by
  refine filtered_loop (check.check_fields_loop source) ?_ ?_ ?_
    xs ys 0#usize 0#usize (by simpa using h)
    ⟨alloc.vec.Vec.new Usize, 0#usize, 0#usize, 0#usize, false, false⟩
  · intro a b i j ha hb s
    unfold check.check_fields_loop
    simp only [ha, hb, ↓reduceIte]
  · intro a i t k ha ht s
    obtain ⟨b, hb, _⟩ := stream_inputs (needs_field_eq source t s)
    conv =>
      lhs
      unfold check.check_fields_loop
    cases b <;> simp only [ha.inside, ha.get, ha.advance, hb, check.field_step, skip_kind t ht,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · intro a b i j t k l ha hb tail s
    unfold check.check_fields_loop
    simp only [ha.inside, hb.inside, ha.get, hb.get, ha.advance, hb.advance, bind_ok,
      ↓reduceIte, tail]

private theorem literals_filtered :
    check.check_literals source xs = check.check_literals source ys := by
  unfold check.check_literals
  simp only [mixed_filtered source xs ys h, conversions_filtered source xs ys h,
    escapes_filtered source xs ys h, digits_filtered source xs ys h]

private theorem filtered_again : ys.val.filter parser.Significant = ys.val := by
  rw [← h]
  simp [List.filter_filter]

theorem check_tokens_filtered :
    check.check_tokens source xs = check.check_tokens source ys := by
  have same : sigToks xs = sigToks ys := by
    simp only [sigToks, List.filter_map]
    exact congrArg (List.map parser.specTok) (h.trans (filtered_again xs ys h).symm)
  by_cases bad : TokenBad (parser.specSrc source) (sigToks xs)
  · obtain ⟨_, hx⟩ := must_retry source xs bad
    rw [same] at bad
    obtain ⟨_, hy⟩ := must_retry source ys bad
    simp only [check.check_tokens, hx, hy, bind_ok, literals_filtered source xs ys h,
      fields_filtered source xs ys h]
  · obtain ⟨_, hx, okx⟩ := stream_inputs (check_tokens_correct source xs)
    obtain ⟨_, hy, oky⟩ := stream_inputs (check_tokens_correct source ys)
    rw [hx, hy, okx.1.2 bad, oky.1.2 (by rwa [← same])]

theorem check_parsed_filtered (arena : tree.Tree) (scan : Bool) :
    check.check_parsed source xs arena scan = check.check_parsed source ys arena scan := by
  unfold check.check_parsed
  rw [check_tokens_filtered source xs ys h]

theorem filtered_calls (rule : parser.dispatch.Rule) (arena : tree.Tree) :
    parser.parse source xs = parser.parse source ys ∧
    parser.parse_rule source xs rule = parser.parse_rule source ys rule ∧
    check.check source xs arena = check.check source ys arena ∧
    check.parse_checked source xs = check.parse_checked source ys := by
  have start : parser.start_parser xs = parser.start_parser ys := by
    obtain ⟨a, ha, va⟩ := stream_inputs (parser.significant_tokens_eq xs)
    obtain ⟨b, hb, vb⟩ := stream_inputs (parser.significant_tokens_eq ys)
    have ab : a = b := alloc.vec.Vec.ext a b
      ((va.trans h).trans (vb.trans (filtered_again xs ys h)).symm)
    unfold parser.start_parser
    rw [ha, hb, ab]
  have tracked : parser.parse_tracked source xs = parser.parse_tracked source ys := by
    unfold parser.parse_tracked
    rw [start]
  exact ⟨by rw [parser.parse, parser.parse, tracked],
    by rw [parser.parse_rule, parser.parse_rule, start],
    check_parsed_filtered source xs ys h arena true,
    by simp only [check.parse_checked, tracked, check_parsed_filtered source xs ys h]⟩

end seedbed_python.checkpass
