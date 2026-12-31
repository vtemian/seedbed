import Proofs.Rust.Cursor
import Proofs.Rust.Stream
import Spec.Rust.Function
open Aeneas

namespace Spec.Rust.Initial

inductive Reading (src : Source) :
    List Terminal → List Token → Except Error (List Span) → Prop
  | done {ts} : Reading src [] ts (.ok [])
  | missing {w ws} : Reading src (w :: ws) [] (.error .invalidStream)
  | reversed {w ws} {t : Token} {ts} (bad : t.stop < t.start) :
      Reading src (w :: ws) (t :: ts) (.error .invalidStream)
  | first {w ws} {t : Token} {ts} (le : t.start ≤ t.stop) (miss : accepts src t.kind t.span w = false) :
      Reading src (w :: ws) (t :: ts) (.error (.expected w t.span))
  | more {w ws} {t : Token} {ts out} (le : t.start ≤ t.stop) (hit : accepts src t.kind t.span w = true)
      (rest : Reading src ws ts out) :
      Reading src (w :: ws) (t :: ts) (out.map (t.span :: ·))

theorem readSequence_reading (src : Source) (ws : List Terminal) (ts : List Token) :
    Reading src ws ts (readSequence src ts ws) := by
  induction ws generalizing ts with
  | nil => exact .done
  | cons w ws ih =>
    cases ts with
    | nil => exact .missing
    | cons t ts =>
      rw [readSequence, demand]
      by_cases le : t.start ≤ t.stop
      · rw [ite_eq_left le]
        cases h : accepts src t.kind t.span w with
        | false => exact .first le h
        | true => exact .more le h (ih ts)
      · rw [ite_eq_right le]
        exact .reversed (Nat.lt_of_not_ge le)

theorem readSequence_iff {src : Source} {ws : List Terminal} {ts : List Token} {out} :
    readSequence src ts ws = out ↔ Reading src ws ts out := by
  refine ⟨fun h => h ▸ readSequence_reading _ _ _, fun h => ?_⟩
  induction h with
  | done | missing => rfl
  | reversed bad => simp [readSequence, demand, Nat.not_le_of_lt bad]
  | first le miss => simp [readSequence, demand, le, miss]
  | more le hit _ ih => simp [readSequence, demand, le, hit, ih]

theorem demand_progress {src : Source} {ts rest : List Token} {w : Terminal} {s : Span}
    (h : demand src ts w = .ok (s, rest)) :
    rest.length < ts.length ∧ ∃ t, ts = t :: rest ∧ t.span = s ∧
      s.start ≤ s.stop ∧ accepts src t.kind s w = true := by
  cases ts with
  | nil => cases h
  | cons t ts =>
    simp only [demand] at h
    split at h
    next le =>
      split at h
      next hit =>
        cases h
        exact ⟨Nat.lt_succ_self _, t, rfl, rfl, le, hit⟩
      next => cases h
    next => cases h

inductive Ended (size : Nat) : List Token → Prop
  | last : Ended size [⟨.eof, size, size⟩]
  | more {t : Token} {ts} (ne : t.kind ≠ .eof) (lo : t.start < t.stop) (hi : t.stop ≤ size)
      (rest : Ended size ts) : Ended size (t :: ts)

theorem ended_visible {size pos : Nat} {ts : List Token} (h : Partition size pos ts) :
    Ended size (visibleSuffix ts 0) := by
  simp only [visibleSuffix, List.drop_zero]
  induction h with
  | done => exact .last
  | more step _ ih =>
    rw [List.filter_cons]
    split
    · exact .more step.2.2.2 (step.1.symm ▸ step.2.1) step.2.2.1 ih
    · exact ih

def Outcome (size n : Nat) (ts : List Token) : Except Error (List Span) → Prop
  | .ok spans => spans = ts.map Token.span ∧ spans.length = n
  | .error (.expected _ s) => s.start ≤ s.stop ∧ s.stop ≤ size
  | .error .invalidStream | .error (.lexical _) => False

theorem readSequence_ended (src : Source) {size : Nat} {ts : List Token} (h : Ended size ts)
    (ws : List Terminal) (hn : .eof ∉ ws) :
    Outcome size (ws.length + 1) ts (readSequence src ts (ws ++ [.eof])) := by
  induction ws generalizing ts with
  | nil =>
    cases h with
    | last => simp [readSequence, demand, accepts, Except.map, Outcome]
    | @more t ts ne lo hi _ =>
      simp [readSequence, demand, lo.le, accepts, ne, Outcome, Token.span, hi]
  | cons w ws ih =>
    have nw : w ≠ .eof := fun e => hn (List.mem_cons.mpr (.inl e.symm))
    cases h with
    | last =>
      have miss : accepts src .eof ⟨size, size⟩ w = false := by
        cases w <;> first | rfl | exact (nw rfl).elim
      simp [readSequence, demand, Token.span, miss, Outcome]
    | @more t ts ne lo hi rest =>
      rw [List.cons_append, readSequence, demand, ite_eq_left lo.le]
      by_cases hit : accepts src t.kind t.span w = true
      · rw [ite_eq_left hit]
        dsimp only
        specialize ih rest (fun e => hn (List.mem_cons_of_mem _ e))
        cases he : readSequence src ts (ws ++ [.eof]) with
        | error e =>
          rw [he] at ih
          cases e <;> exact ih
        | ok spans =>
          rw [he] at ih
          exact ⟨congrArg (t.span :: ·) ih.1, congrArg Nat.succ ih.2⟩
      · rw [ite_eq_right hit]
        exact ⟨lo.le, hi⟩

theorem readSequence_grammar (src : Source) {ts : List Token} (h : Partition src.length 0 ts) :
    let visible := visibleSuffix ts 0
    Outcome src.length 7 visible (readSequence src visible grammar) :=
  readSequence_ended src (ended_visible h)
    [.keywordFn, .nameMain, .openParen, .closeParen, .openBrace, .closeBrace] (by decide)

theorem parseInitial_result (src : Source) (maxIndex limit : Nat) :
    match parseInitial src maxIndex limit with
    | .error (.lexical e) => tokenizeInitial src maxIndex limit = .error e
    | .error (.expected _ s) => s.start ≤ s.stop ∧ s.stop ≤ src.length
    | .error .invalidStream => False
    | .ok f => Partition src.length 0 f.tokens ∧
        Reading src grammar (visibleSuffix f.tokens 0)
          (.ok ((visibleSuffix f.tokens 0).map Token.span)) := by
  unfold parseInitial
  cases he : tokenizeInitial src maxIndex limit with
  | error e => rfl
  | ok ts =>
    have result := tokenizeInitial_result src maxIndex limit
    rw [he] at result
    have h := readSequence_grammar src result.1
    dsimp only at h ⊢
    cases hr : readSequence src (visibleSuffix ts 0) grammar with
    | error e =>
      rw [hr] at h
      cases e <;> first | exact h | exact False.elim h
    | ok spans =>
      rw [hr] at h
      have reading := readSequence_iff.mp hr
      rw [h.1] at reading
      have len := h.2
      iterate 7
        cases spans
        · simp at len
        rename_i head spans
      have hn : spans = [] := by simpa using len
      subst spans
      exact ⟨result.1, reading⟩

end Spec.Rust.Initial
