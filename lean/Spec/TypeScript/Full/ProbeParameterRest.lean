import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ProbeParameterStepRun

namespace Spec.TypeScript.Full

open Initial

def pushProbeParameter (items : Items Node) (entry : ProbeEntry) (stop : Nat) : Items Node :=
  ⟨⟨items.span.start, stop⟩, items.values ++ entry.1.toList, entry.2.isSome⟩

private def extendProbeParameters (items : Items Node) (xs : List ProbeEntry) (stop : Nat) :
    Items Node :=
  let trailing := match xs.getLast? with
    | none => items.trailingComma
    | some last => last.2.isSome
  ⟨⟨items.span.start, stop⟩, items.values ++ xs.filterMap Prod.fst, trailing⟩

def probeParameterRest (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (items : Items Node) (fuel : Nat) : Reply (Items Node) :=
  match gather (probeParameterRead src d extra ctx) items.span.stop fuel with
  | .fail why => .fail why
  | .hit xs last tr => .hit (extendProbeParameters items xs last) last tr

variable {src : Read.Input} {ctx : Context} {pos stop d fuel : Nat} {extra : Rule → Bool}
  {tr : Derivation} {entry : ProbeEntry} {items done : Items Node}

private def probeStepRanks : Ranks :=
  ⟨fun r => if r = .parameter_list then 1 else 0, ranks.strict, 2, by intro r; split <;> decide⟩

theorem probeParameterRead_progress (valid : pos ≤ src.bytes.length)
    (hit : probeParameterRead src d extra ctx pos = .hit entry stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  rw [← eval_probeParameterStep (src := src)] at hit
  have full := Read.eval_pendingStable src (Read.run_stable (incremental_unrestrict extra) src d)
    ctx pos probeParameterStep
  rw [full.fixed (by simp [hit])] at hit
  have more := eval_stable src (run_stable grammar src d (ranks.fuel src)) ctx pos probeParameterStep
  rw [more.resolve_left (by simp [hit])] at hit
  have hg : guarded probeStepRanks grammar false probeParameterStep = true := by decide +kernel
  have adv : advances probeStepRanks probeParameterStep = true := by decide +kernel
  have ok : Settled src.bytes.length pos (advances probeStepRanks probeParameterStep)
      (Doc.eval src.entry src.bytes (Read.run grammar src (d + ranks.fuel src)) ctx pos probeParameterStep) := by
    apply eval_settled _ ctx probeParameterStep hg (Nat.le_refl pos) valid (by simp)
    intro r c q present _ hq _
    exact Ranks.run_settled grammar_checked present hq
      (Nat.lt_of_lt_of_le (ranks.enough src q r) (Nat.le_add_left _ _))
  rw [hit] at ok
  exact ⟨ok.2.2 adv, ok.2.1⟩

theorem probeParameterRead_remaining (valid : pos ≤ src.bytes.length)
    (bound : src.bytes.length - pos < fuel + 1)
    (hit : probeParameterRead src d extra ctx pos = .hit entry stop tr) :
    src.bytes.length - stop < fuel := by
  obtain ⟨lt, le⟩ := probeParameterRead_progress valid hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

private theorem extendProbeParameters_cons (q : Nat) {xs : List ProbeEntry} :
    extendProbeParameters items (entry :: xs) stop =
      extendProbeParameters (pushProbeParameter items entry q) xs stop := by
  obtain ⟨v, comma⟩ := entry
  cases v <;> cases h : xs.getLast? <;>
    simp [extendProbeParameters, pushProbeParameter, List.getLast?_cons, h]

theorem probeParameterRest_span
    (hit : probeParameterRest src d extra ctx items fuel = .hit done stop tr) :
    done.span = ⟨items.span.start, stop⟩ := by
  unfold probeParameterRest at hit
  split at hit
  · contradiction
  · cases hit
    rfl

theorem probeParameterRest_committed : probeParameterRest src d extra ctx items fuel ≠ .fail .miss := by
  unfold probeParameterRest
  cases hg : gather (probeParameterRead src d extra ctx) items.span.stop fuel with
  | fail why =>
    cases why <;> simp
    exact gather_committed hg
  | hit => simp

theorem probeParameterRest_succ (valid : items.span.stop ≤ src.bytes.length) (fuel : Nat) :
    probeParameterRest src d extra ctx items (fuel + 1) =
      match probeParameterRead src d extra ctx items.span.stop with
      | .fail .miss => .hit items items.span.stop {}
      | .fail why => .fail why
      | .hit part q first => prependReply first
          (probeParameterRest src d extra ctx (pushProbeParameter items part q) fuel) := by
  rw [probeParameterRest, gather]
  cases hs : probeParameterRead src d extra ctx items.span.stop with
  | fail why => cases why <;> simp [extendProbeParameters]
  | hit part q first =>
    have lt := (probeParameterRead_progress valid hs).1
    have cursor : (pushProbeParameter items part q).span.stop = q := rfl
    simp only [ite_eq_right (Nat.not_le_of_lt lt), probeParameterRest, cursor]
    cases gather (probeParameterRead src d extra ctx) q fuel with
    | fail => rfl
    | hit => simp only [extendProbeParameters_cons q, prependReply]

def probeParameterItems : Body .parameter_list (Items Node) :=
  .map (fun (p, entries, q) =>
    ⟨⟨p, q⟩, entries.filterMap Prod.fst, (entries.getLast?.bind Prod.snd).isSome⟩)
    (.seq .here (.seq (.many probeParameterStep) .here))

theorem eval_probeParameterItems :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos probeParameterItems =
      probeParameterRest src d extra ctx (emptyArrayItems pos) (src.bytes.length - pos + 1) := by
  rw [probeParameterItems, Doc.eval, Doc.eval, Doc.eval_here]
  dsimp only
  rw [Doc.eval, Doc.eval_many]
  simp only [eval_probeParameterStep (src := src), Doc.eval_here, probeParameterRest, emptyArrayItems]
  cases gather (probeParameterRead src d extra ctx) pos (src.bytes.length - pos + 1) with
  | fail => rfl
  | hit xs last rest =>
    cases hx : xs.getLast? <;> simp [extendProbeParameters, Derivation.append, hx]

end Spec.TypeScript.Full
