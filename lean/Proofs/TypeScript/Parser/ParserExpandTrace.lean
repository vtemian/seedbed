import Proofs.TypeScript.Parser.ParserReplay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

private def kept (s : trace.Trace) (i : Usize) : trace.Trace := { s with live := i }

private theorem kept_tokens (s : trace.Trace) (i : Usize) (le : i.val ≤ s.live.val) :
    (kept s i).tokens = s.tokens.take i.val := by
  simp only [kept, trace.Trace.tokens, List.take_take, Nat.min_eq_left le]

private theorem expand_loop_spec (src : Slice U8) (m : token.Mode) (s : trace.Trace)
    (i : Usize) (h : s.Valid) (le : i.val ≤ s.live.val) :
    expand_loop i src m s ⦃ r out =>
      Committed (kept s i) (physical src m (s.tokens.drop i.val)) r out ⦄ := by
  unfold expand_loop
  apply WP.spec_bind (trace.Trace.trace_token_spec s i h)
  intro item eq
  subst item
  by_cases hi : i.val < s.tokens.length
  case neg =>
    have done : i.val = s.tokens.length := Nat.le_antisymm
      (le.trans (trace.Trace.tokens_length h).symm.le) (Nat.le_of_not_lt hi)
    have fixed : (kept s i).tokens = s.tokens := by rw [kept_tokens s i le, done, List.take_length]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), WP.spec_ok, done, List.drop_length]
    exact ⟨h, by simp [fixed], Or.inr ⟨rfl, by simp [fixed, physical]⟩⟩
  have live : i.val < s.live.val := hi.trans_le (trace.Trace.tokens_length h).le
  rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi, physical_cons]
  apply WP.spec_bind (recover_spec src m s.tokens[i.val])
  intro pair same
  rw [← same]
  cases pair with
  | none =>
    step as ⟨j, hj⟩
    have lj : j.val ≤ s.live.val := by scalar_tac
    have saved : (kept s j).tokens = (kept s i).tokens ++ [s.tokens[i.val]] := by
      rw [kept_tokens s j lj, kept_tokens s i le, hj, List.take_add_one,
        List.getElem?_eq_getElem hi]
      rfl
    apply WP.spec_mono (expand_loop_spec src m s j h lj)
    rintro ⟨r, out⟩ post
    rw [hj] at post
    exact post.prepend (by rw [saved]; exact List.prefix_append ..)
      (by rw [saved, List.map_append]; rfl)
  | some packet =>
    apply WP.spec_bind (trace.Trace.document_tail_spec s i h live)
    rintro ⟨tail, base⟩ ⟨valid, fixed, moved⟩
    rw [← kept_tokens s i le] at fixed
    apply WP.spec_bind (Packet.commit_spec packet base valid)
    rintro ⟨reply, stage⟩ ⟨ok, more, (⟨rfl, size⟩ | ⟨rfl, seen⟩)⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rw [fixed] at more
      exact ⟨ok, more, Or.inl ⟨rfl, size⟩⟩
    step as ⟨cf, hcf⟩
    subst cf
    apply WP.spec_mono (append_tail_spec src m stage tail ok)
    rintro ⟨r, out⟩ post
    rw [moved] at post
    rw [fixed] at more seen
    exact post.prepend more seen
termination_by s.live.val - i.val
decreasing_by scalar_decr_tac

theorem expand_spec (src : Slice U8) (m : token.Mode) (base s : trace.Trace)
    (h : base.Valid) (hs : s.Valid) (ext : base.tokens <+: s.tokens)
    {xs : List Token} (seen : s.tokens.map specToken = base.tokens.map specToken ++ xs) :
    expand src m s base.live ⦃ r out =>
      Committed base (xs.flatMap (Initial.Doc.expandToken (specSource src) (specMode m))) r out ⦄ := by
  have le : base.live.val ≤ s.live.val := by
    simpa only [trace.Trace.tokens_length h, trace.Trace.tokens_length hs] using ext.length_le
  obtain ⟨suffix, logical⟩ := ext
  have fixed : (kept s base.live).tokens = base.tokens := by
    rw [kept_tokens s base.live le, ← logical, ← trace.Trace.tokens_length h, List.take_left]
  have rest : (s.tokens.drop base.live.val).map specToken = xs := by
    rw [← logical, ← trace.Trace.tokens_length h, List.drop_left]
    rw [← logical, List.map_append] at seen
    exact List.append_cancel_left seen
  apply WP.spec_mono (expand_loop_spec src m s base.live hs le)
  rintro ⟨r, out⟩ post
  simpa only [Committed, physical, fixed, rest] using post

end seedbed_typescript.parser.reader
