import Spec.TypeScript.Lexical.RegexpLiteral

namespace Spec.TypeScript

variable {src : Source} {pos origin : Nat} {d : Diagnostic} {r : RegexpLiteral}

theorem regexpClass_error :
    regexpClass src origin pos = .error d ↔
      ∃ start last, matchBytes src pos [91] = some start ∧
        RegexpSteps (regexpClassStep src origin) start last ∧
        regexpClassStep src origin last = .error d := by
  cases h : matchBytes src pos [91] with
  | none => simp [regexpClass, h]
  | some start =>
    have he := regexpRun_error (progress := regexpClassStep_progress src origin) (pos := start) (d := d)
    simp [regexpClass, h, ← he, Except.map]
    split <;> simp_all

theorem regexpLiteral_error :
    regexpLiteral src pos = .error d ↔
      ∃ start, regexpOpen src pos = some start ∧
        ((∃ last, RegexpSteps (regexpBodyStep src pos) start last ∧ regexpBodyStep src pos last = .error d) ∨
         ∃ close last, regexpBody src pos start = .ok close ∧
           RegexpSteps (regexpFlagStep src) (close + 1) last ∧ regexpFlagStep src last = .error d) := by
  constructor
  · intro h
    unfold regexpLiteral at h
    split at h
    · contradiction
    next start ho =>
      refine ⟨start, ho, ?_⟩
      split at h
      next err he => cases h; exact .inl (regexpRun_error.mp he)
      next close hb =>
        split at h
        next err he =>
          cases h
          obtain ⟨last, steps, hend⟩ := regexpRun_error.mp he
          exact .inr ⟨close, last, hb, steps, hend⟩
        · contradiction
  · rintro ⟨start, ho, he | ⟨close, last, hb, steps, hend⟩⟩
    · have h : regexpBody src pos start = .error d := regexpRun_error.mpr he
      simp [regexpLiteral, ho, h]
    · have h : regexpFlags src (close + 1) = .error d := regexpRun_error.mpr ⟨last, steps, hend⟩
      simp [regexpLiteral, ho, hb, h]

theorem regexpLiteral_valid (h : regexpLiteral src pos = .ok (some r)) :
    r.span.start = pos ∧ pos + 1 < r.close ∧ r.close + 1 ≤ r.span.stop ∧ r.span.stop ≤ src.length := by
  obtain ⟨hs, ho, hb, hf⟩ := regexpLiteral_some.mp h
  obtain ⟨hm, hn, _⟩ := regexpOpen_some.mp ho
  obtain ⟨steps, hc⟩ := regexpBody_ok.mp hb
  have hp := (steps.bounds (regexpBodyStep_progress src pos) ((matchBytes_bounds hm).2 (by decide))).1
  refine ⟨hs, Nat.lt_of_le_of_ne hp ?_, regexpFlags_bounds ((matchBytes_bounds hc).2 (by decide)) hf⟩
  intro he
  rw [he, hc] at hn
  contradiction

theorem regexpLiteral_boundary (h : regexpLiteral src pos = .ok (some r)) :
    RegexpSteps (regexpBodyStep src pos) (pos + 1) r.close ∧
    matchBytes src r.close [47] = some (r.close + 1) ∧
    RegexpSteps (regexpFlagStep src) (r.close + 1) r.span.stop ∧
    (sourceCharacter src r.span.stop = .eof ∨
      ∃ v q, sourceCharacter src r.span.stop = .scalar v q ∧ identifierPartCode v = false) := by
  obtain ⟨_, _, hb, hf⟩ := regexpLiteral_some.mp h
  obtain ⟨body, hc⟩ := regexpBody_ok.mp hb
  obtain ⟨flags, he⟩ := regexpRun_ok.mp hf
  exact ⟨body, hc, flags, regexpFlagStep_none.mp he⟩

theorem RegexpSteps.le_stop {step : Nat → RegexpStepResult} {stop q : Nat}
    (advance : RegexpProgress src step) (hp : pos ≤ src.length)
    (run : regexpRun src step advance pos = .ok stop) (steps : RegexpSteps step pos q) :
    q ≤ stop := by
  induction steps with
  | nil => exact (regexpRun_bounds hp run).1
  | cons h _ ih =>
    rw [regexpRun.eq_def src step advance, h] at run
    exact ih (advance h).2 run

theorem regexpLiteral_longest (h : regexpLiteral src pos = .ok (some r)) {q : Nat} :
    (RegexpSteps (regexpBodyStep src pos) (pos + 1) q → q ≤ r.close) ∧
    (RegexpSteps (regexpFlagStep src) (r.close + 1) q → q ≤ r.span.stop) := by
  obtain ⟨_, ho, hb, hf⟩ := regexpLiteral_some.mp h
  have hp := (matchBytes_bounds (regexpOpen_some.mp ho).1).2 (by decide)
  have hc := (matchBytes_bounds (regexpBody_ok.mp hb).2).2 (by decide)
  exact ⟨RegexpSteps.le_stop (regexpBodyStep_progress src pos) hp hb,
    RegexpSteps.le_stop (regexpFlagStep_progress src) hc hf⟩

def RegexpLiteral.spans (r : RegexpLiteral) : List Span :=
  [⟨r.span.start, r.span.start + 1⟩, ⟨r.span.start + 1, r.close⟩,
   ⟨r.close, r.close + 1⟩, ⟨r.close + 1, r.span.stop⟩]

theorem regexpLiteral_spans (h : regexpLiteral src pos = .ok (some r)) :
    Covers src.length pos r.span.stop r.spans := by
  obtain ⟨hs, hb, hf, he⟩ := regexpLiteral_valid h
  unfold RegexpLiteral.spans
  rw [hs]
  exact ⟨rfl, Nat.le_succ _, rfl, Nat.le_of_lt hb, rfl, Nat.le_succ _, rfl, hf, rfl, he⟩

theorem regexpLiteral_rebuild (h : regexpLiteral src pos = .ok (some r)) :
    r.spans.flatMap (·.bytes src) ++ src.drop r.span.stop = src.drop pos :=
  (regexpLiteral_spans h).rebuild

theorem regexpLiteral_bytes (h : regexpLiteral src pos = .ok (some r)) :
    r.spans.flatMap (·.bytes src) = r.span.bytes src := by
  apply List.append_cancel_right (bs := src.drop r.span.stop)
  rw [regexpLiteral_rebuild h, Span.bytes, (regexpLiteral_valid h).1]
  have hp := (regexpLiteral_spans h).bounds.1
  have hd : (src.drop pos).drop (r.span.stop - pos) = src.drop r.span.stop := by
    rw [List.drop_drop, Nat.add_sub_of_le hp]
  rw [← hd, List.take_append_drop]

end Spec.TypeScript
