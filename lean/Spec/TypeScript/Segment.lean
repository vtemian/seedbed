import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial

inductive Segment (src : Source) (mode : Mode) : Nat → Nat → List Token → Prop where
  | empty {p} : p ≤ src.length → Segment src mode p p []
  | cons {p t q ts} : scan src p t.goal mode = .ok t → t.kind ≠ .eof →
      Segment src mode t.span.stop q ts → Segment src mode p q (t :: ts)

namespace Segment

variable {src : Source} {mode : Mode} {p q r : Nat} {t : Token} {ts us : List Token} {goal : Goal}

theorem one (hs : scan src p goal mode = .ok t) (hn : t.kind ≠ .eof) :
    Segment src mode p t.span.stop [t] :=
  .cons (by rwa [(scan_valid hs).2.1]) hn (.empty (scan_progress hs hn).2)

theorem append (h : Segment src mode p q ts) (h' : Segment src mode q r us) :
    Segment src mode p r (ts ++ us) := by
  induction h with
  | empty => exact h'
  | cons hs hn _ ih => exact .cons hs hn (ih h')

theorem bounds (h : Segment src mode p q ts) : p ≤ q ∧ q ≤ src.length := by
  induction h with
  | empty hp => exact ⟨Nat.le_refl _, hp⟩
  | cons hs hn _ ih =>
    exact ⟨Nat.le_trans (Nat.le_of_lt (scan_progress hs hn).1) ih.1, ih.2⟩

theorem progress (h : Segment src mode p q ts) : p < q ↔ ts ≠ [] := by
  cases h with
  | empty => simp
  | cons hs hn rest =>
    exact ⟨fun _ => List.cons_ne_nil _ _, fun _ =>
      Nat.lt_of_lt_of_le (scan_progress hs hn).1 rest.bounds.1⟩

theorem finish (h : Segment src mode p q ts) (hs : scan src q goal mode = .ok t) (he : t.kind = .eof) :
    replay src p ((ts ++ [t]).map Token.goal) mode = some (ts ++ [t]) := by
  induction h with
  | empty =>
    simp [replay, (scan_valid hs).2.1, hs, he]
  | cons hx hn _ ih =>
    simp only [List.cons_append, List.map_cons, replay, hx, hn, ↓reduceIte, ih hs]
    rfl

end Segment

end Spec.TypeScript.Initial
