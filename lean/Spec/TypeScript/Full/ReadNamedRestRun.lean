import Spec.TypeScript.Full.ReadNamedEntryRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d stop start fuel : Nat} {importing : Bool}
  {tr : Derivation} {values : List Node} {r : Rule}

def namedPairReply (src : Input) (ctx : Context) (d : Nat) (importing : Bool) (pos : Nat) :
    Reply (Token × Node) :=
  match namedCommaToken src ctx pos with
  | .fail reason => .fail reason
  | .hit comma q first =>
    match namedEntryReply src ctx q d importing with
    | .fail reason => .fail reason
    | .hit value next rest => .hit (comma, value) next (first.append rest)

theorem eval_namedPairs :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (.many (.seq (tok .comma) (namedMember (r := r) importing))) =
      gather (namedPairReply src ctx d importing) pos (src.length - pos + 1) := by
  rw [Doc.eval_many]
  have step : (fun q => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx q
      (.seq (tok .comma) (namedMember (r := r) importing))) =
      namedPairReply src ctx d importing := by
    funext q
    rw [Doc.eval, eval_namedCommaToken (src := src), namedPairReply]
    cases namedCommaToken src ctx q with
    | fail => rfl
    | hit _ p _ =>
      simp only [eval_namedEntry (src := src)]
      cases namedEntryReply src ctx p d importing <;> rfl
  rw [Input.length, step]

theorem namedGather_committed :
    gather (namedPairReply src ctx d importing) pos fuel ≠ .fail .miss := by
  induction fuel generalizing pos with
  | zero => simp [gather]
  | succ fuel ih =>
    rw [gather]
    cases namedPairReply src ctx d importing pos with
    | fail reason => cases reason <;> simp
    | hit pair next first =>
      dsimp only
      split
      · simp
      · cases hg : gather (namedPairReply src ctx d importing) next fuel with
        | hit => simp
        | fail reason =>
          cases reason <;> simp
          exact ih (pos := next) hg

def namedRest (src : Input) (ctx : Context) (pos d : Nat) (importing : Bool)
    (start : Nat) (values : List Node) (fuel : Nat) : Reply (Items Node) :=
  match gather (namedPairReply src ctx d importing) pos fuel with
  | .fail reason => .fail reason
  | .hit pairs last more =>
    match optReply last (namedCommaToken src ctx last) with
    | .fail reason => .fail reason
    | .hit trailing next ending =>
      .hit ⟨⟨start, next⟩, values ++ pairs.map Prod.snd, trailing.isSome⟩ next (more.append ending)

theorem namedRest_committed : namedRest src ctx pos d importing start values fuel ≠ .fail .miss := by
  unfold namedRest
  cases hg : gather (namedPairReply src ctx d importing) pos fuel with
  | fail reason =>
    cases reason <;> simp
    exact namedGather_committed hg
  | hit pairs last more =>
    dsimp only
    cases namedCommaToken src ctx last with
    | fail reason => cases reason <;> simp [optReply]
    | hit => simp [optReply]

theorem namedPair_remaining {q : Nat} {value : Node} {first : Derivation}
    (bound : src.length - pos < fuel + 1)
    (hc : namedCommaReply src ctx pos = .hit q q first)
    (he : namedEntryReply src ctx q d importing = .hit value stop tr) :
    src.length - stop < fuel := by
  have comma := (namedCommaReply_progress hc).2
  obtain ⟨lt, le⟩ := namedEntry_progress comma.2 he
  have step := Nat.lt_trans comma.1 lt
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step le) step)
    (Nat.le_of_lt_succ bound)

theorem namedRest_succ (fuel : Nat) :
    namedRest src ctx pos d importing start values (fuel + 1) =
      match namedCommaReply src ctx pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, values, false⟩ pos {}
      | .fail reason => .fail reason
      | .hit q _ first =>
        match namedEntryReply src ctx q d importing with
        | .fail .miss => .hit ⟨⟨start, q⟩, values, true⟩ q first
        | .fail reason => .fail reason
        | .hit value next rest =>
          prependReply (first.append rest)
            (namedRest src ctx next d importing start (values ++ [value]) fuel) := by
  rw [namedRest, gather, namedPairReply, namedCommaReply]
  cases hc : namedCommaToken src ctx pos with
  | fail reason => cases reason <;> simp [hc, optReply, Derivation.append]
  | hit comma q first =>
    dsimp only
    cases he : namedEntryReply src ctx q d importing with
    | fail reason => cases reason <;> simp [hc, optReply, Derivation.append]
    | hit value next rest =>
      have step := namedCommaToken_progress hc
      have lt := Nat.lt_trans step.1 (namedEntry_progress step.2 he).1
      simp only [ite_eq_right (Nat.not_le_of_lt lt), namedRest]
      cases gather (namedPairReply src ctx d importing) next fuel with
      | fail => rfl
      | hit pairs last more =>
        dsimp only
        cases optReply last (namedCommaToken src ctx last)
          <;> simp [prependReply, Derivation.append]

end Spec.TypeScript.Full.Read
