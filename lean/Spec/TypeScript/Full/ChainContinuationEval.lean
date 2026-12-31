import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.UpdateEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {xs : List Suffix} {tr : Derivation}

theorem chainContinuation_hit {typed : Bool}
    (hit : Doc.eval src.entry src.bytes call ctx pos (chainContinuation typed) = .hit xs stop tr) :
    (∃ s, Doc.eval src.entry src.bytes call ctx pos (takenSuffix chainTagged) = .hit s stop tr ∧ xs = [s]) ∨
    ∃ bangs q first member rest,
      Repeated (fun p => Doc.eval src.entry src.bytes call ctx p (takenSuffix (r := .optional_chain)
        (nonNullSuffix ⟨"non_null", by decide⟩))) pos bangs q first ∧
      Doc.eval src.entry src.bytes call ctx q (takenSuffix (chainMember typed)) = .hit member stop rest ∧
      xs = bangs ++ [member] ∧ tr = first.append rest := by
  rw [chainContinuation, Doc.eval] at hit
  split at hit
  · obtain ⟨⟨bangs, member⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
    obtain ⟨q, first, rest, hb, hm, rfl⟩ := Doc.eval_seq_hit.mp h
    exact .inr ⟨bangs, q, first, member, rest, (Doc.eval_many_hit.mp hb).2, hm, rfl, rfl⟩
  · exact .inl (Doc.eval_map_hit.mp hit)

abbrev chainBang : Body .optional_chain Suffix :=
  takenSuffix (nonNullSuffix ⟨"non_null", by decide⟩)

abbrev ordinaryBang : Body .left_hand_side Suffix :=
  takenSuffix (nonNullSuffix ⟨"non_null", by decide⟩)

def ordinaryBangTrace (trace : Derivation) : Derivation :=
  { trace with marks := trace.marks.map (fun m => { m with rule := .left_hand_side }) }

theorem chainBangs_replay
    (steps : Repeated (fun p => Doc.eval src.entry src.bytes call ctx p chainBang) pos xs stop tr) :
    (∀ s ∈ xs, s.access = .nonNull) ∧
      Repeated (fun p => Doc.eval src.entry src.bytes call ctx p ordinaryBang) pos xs stop (ordinaryBangTrace tr) := by
  induction steps with
  | @stop p miss =>
    refine ⟨by simp, .stop ?_⟩
    simp only [chainBang, ordinaryBang, takenSuffix, nonNullSuffix, postfixToken, tok, Doc.eval] at miss ⊢
    rw [ite_eq_left (by rfl)] at miss ⊢
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | error => simp [hs] at miss
    | ok t =>
      by_cases h : t.kind = .bang ∧ t.kind ≠ .eof <;>
        cases hb : t.precedingLineBreak <;> simp [hs, h, hb] at miss ⊢
  | @next p a q first ys last rest step lt _ ih =>
    obtain ⟨hstop, h⟩ := takenSuffix_hit step
    obtain ⟨t, hs, hk, hb, ha, hq, rfl⟩ := (nonNullSuffix_hit _ (by rfl)).mp h
    have head : Doc.eval src.entry src.bytes call ctx p ordinaryBang = .hit a q
        ⟨[t], [⟨.left_hand_side, "non_null", p, q⟩]⟩ := by
      obtain ⟨action, endPos⟩ := a
      change endPos = q at hstop
      subst endPos
      refine Doc.eval_map_hit.mpr ⟨(action, q), Doc.eval_seq_hit.mpr
        ⟨q, ⟨[t], [⟨.left_hand_side, "non_null", p, q⟩]⟩, {}, ?_, Doc.eval_here .., rfl⟩, rfl⟩
      exact (nonNullSuffix_hit _ (by rfl)).mpr ⟨t, hs, hk, hb, ha, hq, rfl⟩
    refine ⟨List.forall_mem_cons.mpr ⟨ha, ih.1⟩, ?_⟩
    simpa [ordinaryBangTrace, Derivation.append] using Repeated.next head lt ih.2

theorem chainContinuation_rollback {typed : Bool}
    (tag : Doc.eval src.entry src.bytes call ctx pos (takenSuffix chainTagged) = .fail .miss)
    (bangs : Doc.eval src.entry src.bytes call ctx pos (.many chainBang) = .hit xs stop tr)
    (member : Doc.eval src.entry src.bytes call ctx stop (chainMember typed) = .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos (chainContinuation typed) = .fail .miss ∧
      Doc.eval src.entry src.bytes call ctx pos (.many ordinaryBang) = .hit xs stop (ordinaryBangTrace tr) := by
  constructor
  · rw [chainContinuation, Doc.eval_choice, Doc.eval_map, tag]
    change Doc.eval src.entry src.bytes call ctx pos
      (.map _ (.seq (.many chainBang) (takenSuffix (chainMember typed)))) = _
    rw [Doc.eval_map, Doc.eval_seq, bangs]
    simp [takenSuffix, Doc.eval_map, Doc.eval_seq, member, bindReply]
  · obtain ⟨bound, steps⟩ := Doc.eval_many_hit.mp bangs
    exact Doc.eval_many_hit.mpr ⟨bound, (chainBangs_replay steps).2⟩

end Spec.TypeScript.Full
