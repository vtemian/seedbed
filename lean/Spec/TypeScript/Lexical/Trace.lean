import Spec.TypeScript.Lexical.Lexeme

namespace Spec.TypeScript.Initial

private theorem scanLeading_valid {src : Source} {pos start : Nat} {goal : Goal} {items : List Trivia}
    (hp : pos ≤ src.length) (h : scanLeading src pos goal = .ok (items, start)) :
    Covers src.length pos start (items.map Trivia.span) ∧
    (∀ a ∈ items, a.span.start < a.span.stop) ∧ start ≤ src.length := by
  unfold scanLeading at h
  split at h
  · cases h
    exact ⟨⟨rfl, hp⟩, by simp, hp⟩
  · obtain ⟨hc, hw, hs, _⟩ := leading_valid hp h
    exact ⟨hc, hw, hs⟩

theorem scan_valid {src : Source} {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : scan src pos goal mode = .ok t) :
    Token.ValidAt src.length pos t ∧ t.goal = goal ∧ (t.kind ≠ .eof → pos < t.span.stop) := by
  unfold scan at h
  split at h
  · contradiction
  next hp =>
    split at h
    · contradiction
    next items start hl =>
      split at h
      · contradiction
      next kind stop flags hk =>
        cases h
        obtain ⟨hc, hw, hs⟩ := scanLeading_valid (Nat.le_of_not_gt hp) hl
        obtain ⟨ha, hb, hv⟩ := goalLexeme_valid hs hk
        refine ⟨⟨hc.append ⟨rfl, ha, rfl, hb⟩, hw, ?_⟩, rfl, ?_⟩
        · split at hv
          next he => simp [he, hv.1, hv.2]
          next he => simpa [he] using hv
        · intro hn
          exact Nat.lt_of_le_of_lt hc.bounds.1 (by simpa [hn] using hv)

theorem scan_progress {src : Source} {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : scan src pos goal mode = .ok t) (hn : t.kind ≠ .eof) :
    pos < t.span.stop ∧ t.span.stop ≤ src.length :=
  ⟨(scan_valid h).2.2 hn, (scan_valid h).1.1.bounds.2⟩

theorem scan_eof_iff {src : Source} {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : scan src pos goal mode = .ok t) : t.kind = .eof ↔ t.span.start = src.length := by
  have hv := (scan_valid h).1
  constructor
  · intro he
    have hh : t.span = ⟨src.length, src.length⟩ := by simpa [he] using hv.2.2
    exact congrArg Span.start hh
  · intro hs
    by_cases he : t.kind = .eof
    · exact he
    have hl : t.span.start < t.span.stop := by simpa [he] using hv.2.2
    exact False.elim (Nat.not_lt_of_ge hv.1.bounds.2 (hs ▸ hl))

theorem scan_at_end (src : Source) (goal : Goal) (mode : Mode) :
    scan src src.length goal mode = .ok ⟨.eof, ⟨src.length, src.length⟩, [], goal, .plain⟩ := by
  have hr : readByte src src.length = none := by simp [readByte]
  have hn : lineTerminatorSequence src src.length = none := by
    rw [← line_drop_none, List.drop_length]
    rfl
  have ht : triviaStep src src.length = .ok none := by
    simp [triviaStep, sourceStart_at_end, ordinaryTrivia, conflictMarker_end, hn, spaceCursor_end, comment,
      singleLineComment, multiLineComment, matchBytes, hr]
  have hl : leading src src.length = .ok ([], src.length) := by
    rw [leading]
    split <;> simp_all
  simp [scan, scanLeading, hl, goalLexeme_end]

theorem scan_jsx_child {src : Source} {pos : Nat} {t : Token} {mode : Mode}
    (h : scan src pos .jsxChild mode = .ok t) : t.span.start = pos ∧ t.leading = [] := by
  simp only [scan, scanLeading, ite_true] at h
  split at h
  · contradiction
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

def replay (src : Source) (pos : Nat) (goals : List Goal) (mode : Mode) :
    Option (List Token) :=
  match goals with
  | [] => none
  | goal :: goals =>
    match scan src pos goal mode with
    | .error _ => none
    | .ok t =>
      if t.kind = .eof then if goals = [] then some [t] else none
      else (replay src t.span.stop goals mode).map (t :: ·)

theorem replay_valid {src : Source} {pos : Nat} {goals : List Goal} {ts : List Token} {mode : Mode}
    (h : replay src pos goals mode = some ts) :
    FileTrace src.length pos ts ∧ ts.map Token.goal = goals := by
  induction goals generalizing pos ts with
  | nil => cases h
  | cons goal goals ih =>
    rw [replay] at h
    split at h
    · contradiction
    next t hs =>
      obtain ⟨hv, hg, _⟩ := scan_valid hs
      split at h
      next he =>
        split at h
        next hnil =>
          cases h
          exact ⟨.eof hv he, by simp [hg, hnil]⟩
        · contradiction
      next he =>
        obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hf, hm⟩ := ih hr
        exact ⟨.cons hv he hf, by simp [hg, hm]⟩

theorem replay_rebuild {src : Source} {goals : List Goal} {ts : List Token} {mode : Mode}
    (h : replay src 0 goals mode = some ts) : Spec.TypeScript.rebuild src ts = src :=
  (replay_valid h).1.rebuild

end Spec.TypeScript.Initial
