import Proofs.TypeScript.Parser.ParserReplay
import Proofs.TypeScript.Parser.FullHintExpansion
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

private def kept (s : trace.Trace) (i : Usize) : trace.Trace := { s with live := i }

private theorem kept_entries (s : trace.Trace) (i : Usize) (le : i.val ≤ s.live.val) :
    (kept s i).entries = s.entries.take i.val := by
  simp only [kept, trace.Trace.entries, List.take_take, Nat.min_eq_left le]

private theorem expand_loop_spec (src : Slice U8) (m : token.Mode) (s : trace.Trace)
    (i : Usize) (h : s.Valid) (le : i.val ≤ s.live.val)
    (stable : trace.Replays (specSource src) (specMode m) (s.entries.drop i.val)) :
    expand_loop i src m s ⦃ r out =>
      Committed (kept s i)
        (trace.physical (specSource src) (specMode m) (s.entries.drop i.val)) r out ⦄ := by
  unfold expand_loop
  apply WP.spec_bind (trace.Trace.trace_slot_spec s i h)
  intro item eq
  subst item
  by_cases hi : i.val < s.entries.length
  case neg =>
    have done : i.val = s.entries.length := Nat.le_antisymm
      (le.trans (trace.Trace.entries_length h).symm.le) (Nat.le_of_not_lt hi)
    have fixed : (kept s i).entries = s.entries := by
      rw [kept_entries s i le, done, List.take_length]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), WP.spec_ok, done, List.drop_length]
    exact ⟨h, by simp [fixed], Or.inr ⟨rfl, by
      rw [trace.physical_empty, trace.View.append_empty, trace.Trace.observed_eq fixed]⟩⟩
  have live : i.val < s.live.val := hi.trans_le (trace.Trace.entries_length h).le
  rw [List.drop_eq_getElem_cons hi] at stable
  obtain ⟨openSlot, preserved⟩ := stable _ (List.mem_cons_self ..)
  have rest : trace.Replays (specSource src) (specMode m) (s.entries.drop (i.val + 1)) :=
    fun x hx => stable x (List.mem_cons_of_mem _ hx)
  rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi, trace.physical_cons]
  apply WP.spec_bind (recover_spec src m s.entries[i.val].token)
  intro pair same
  cases pair with
  | none =>
    rw [trace.physical_raw same.symm]
    step as ⟨j, hj⟩
    have lj : j.val ≤ s.live.val := by scalar_tac
    have saved : (kept s j).entries = (kept s i).entries ++ [s.entries[i.val]] := by
      rw [kept_entries s j lj, kept_entries s i le, hj, List.take_add_one,
        List.getElem?_eq_getElem hi]
      rfl
    apply WP.spec_mono (expand_loop_spec src m s j h lj (by rw [hj]; exact rest))
    rintro ⟨r, out⟩ post
    rw [hj] at post
    exact post.prepend (by rw [saved]; exact List.prefix_append ..)
      (by rw [trace.Trace.observed, saved, trace.view_push _ _ openSlot]; rfl)
  | some packet =>
    apply WP.spec_bind (trace.Trace.document_tail_spec s i h live)
    rintro ⟨tail, base⟩ ⟨valid, fixed, moved⟩
    rw [← kept_entries s i le] at fixed
    apply WP.spec_bind (Packet.commit_spec packet base s.entries[i.val] valid
      openSlot preserved same)
    rintro ⟨reply, stage⟩ ⟨ok, more, (⟨rfl, size⟩ | ⟨rfl, seen⟩)⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rw [fixed] at more
      exact ⟨ok, more, Or.inl ⟨rfl, size⟩⟩
    step as ⟨cf, hcf⟩
    subst cf
    apply WP.spec_mono (append_tail_spec src m stage tail ok (by rw [moved]; exact rest))
    rintro ⟨r, out⟩ post
    rw [moved] at post
    rw [fixed] at more
    rw [trace.Trace.observed_eq fixed] at seen
    exact post.prepend more seen
termination_by s.live.val - i.val
decreasing_by scalar_decr_tac

theorem expand_spec (src : Slice U8) (m : token.Mode) (base s : trace.Trace)
    (h : base.Valid) (hs : s.Valid) (ext : base.entries <+: s.entries)
    {tr : Initial.Derivation} (seen : s.observed = base.observed ++ tr.observed)
    (stable : ∀ t ∈ tr.tokens, Initial.Doc.Stable (specSource src) (specMode m) t) :
    expand src m s base.live ⦃ r out =>
      Committed base (Initial.Doc.expandTrace (specSource src) (specMode m) tr).observed r out ⦄ := by
  have le : base.live.val ≤ s.live.val := by
    simpa only [trace.Trace.entries_length h, trace.Trace.entries_length hs] using ext.length_le
  obtain ⟨suffix, logical⟩ := ext
  have fixed : (kept s base.live).entries = base.entries := by
    rw [kept_entries s base.live le, ← logical, ← trace.Trace.entries_length h, List.take_left]
  have rest : s.entries.drop base.live.val = suffix := by
    rw [← logical, ← trace.Trace.entries_length h, List.drop_left]
  obtain ⟨replays, append⟩ := trace.Trace.observed_expansion logical seen stable
  apply WP.spec_mono (expand_loop_spec src m s base.live hs le (by rw [rest]; exact replays))
  rintro ⟨r, out⟩ ⟨valid, prefix, done⟩
  rw [fixed] at prefix
  refine ⟨valid, prefix, ?_⟩
  rw [trace.Trace.observed_eq fixed, rest, append] at done
  exact done

end seedbed_typescript.parser.reader
