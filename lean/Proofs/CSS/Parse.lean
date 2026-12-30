import Proofs.CSS.Action
import Proofs.CSS.File
import Proofs.CSS.Tokenize
import Spec.CSS.Parse

namespace Spec.CSS

variable {src : Source} {ts rest : List Token} {size p i : Nat} {s : Build}

namespace Build

theorem closing_iff {block : Bool} {body : List Row} :
    Closing size s block body ↔ drain size block s.rows s.pending = body := by
  obtain ⟨ms, rows⟩ := s
  induction ms generalizing rows block with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; exact .done
  | cons m ms ih =>
    constructor
    · intro h
      cases h with
      | pop prior => exact (ih _).mp prior
    · intro h; exact .pop ((ih _).mpr h)

theorem Ready.drain (h : Ready s size size) (block : Bool) :
    let rows := Build.drain size block s.rows s.pending
    Built ⟨[], rows⟩ size size ∧ rows.flatMap Row.tokens = s.tokens ∧ rows.length = s.count := by
  obtain ⟨ms, rows⟩ := s
  induction ms generalizing rows block with
  | nil => exact ⟨h.toBuilt, rfl, (Nat.zero_add _).symm⟩
  | cons m ms ih =>
    have next := (h.endMark block).ready
    obtain ⟨valid, tokens, length⟩ := ih (m.kind == .block) (rows ++ [m.finish size block]) next
    exact ⟨valid, tokens.trans (tokens_endMark ⟨m :: ms, rows⟩ size block),
      length.trans (count_endMark ⟨m :: ms, rows⟩ size block)⟩

theorem runs_iff {body : List Row} (trace : Trace src.length (scan src) p rest) :
    Runs src ts s i rest body ↔
      (walk src ts (componentEnds ts) s i rest).finish src.length = body := by
  induction trace generalizing s i with
  | done =>
    rw [walk, ite_eq_left (show (eof src.length).kind = .eof from rfl)]
    constructor
    · intro h
      cases h with
      | stop last => exact closing_iff.mp last
      | advance ne _ => exact False.elim (ne rfl)
    · intro h; exact .stop (closing_iff.mpr h)
  | step _ live _ ih =>
    rw [walk, ite_eq_right live.2.2.2]
    constructor
    · intro h
      cases h with
      | stop _ => exact False.elim (live.2.2.2 rfl)
      | advance _ next => exact ih.mp next
    · intro h; exact .advance live.2.2.2 (ih.mpr h)

theorem walk_trace (trace : Trace src.length (scan src) p rest) (ready : Ready s src.length p)
    (bound : s.count ≤ 3 * p) (ts : List Token) (ends : List Nat) (i : Nat) :
    let result := walk src ts ends s i rest
    Ready result src.length src.length ∧ result.count ≤ 3 * src.length ∧
      result.tokens ++ [eof src.length] = s.tokens ++ rest := by
  induction trace generalizing s i with
  | done =>
    rw [walk, ite_eq_left (show (eof src.length).kind = .eof from rfl)]
    exact ⟨ready, bound, rfl⟩
  | @step p t rest _ live _ ih =>
    rw [walk, ite_eq_right live.2.2.2]
    have count : (s.act src ts ends i t).count ≤ 3 * t.stop := by
      apply Nat.le_trans (count_act _ _ _ _ _ _)
      have step := Nat.mul_le_mul_left 3 (show p + 1 ≤ t.stop from live.2.1)
      rw [Nat.mul_succ] at step
      exact Nat.le_trans (Nat.add_le_add_right bound 3) step
    obtain ⟨valid, len, tokens⟩ := ih (ready.act live src ts ends i) count (i + 1)
    rw [tokens_act, List.append_assoc] at tokens
    exact ⟨valid, len, tokens⟩

end Build

theorem trailer_file {rows : List Row} (h : Build.Built ⟨[], rows⟩ size size) :
    File (trailer size rows) size := by
  refine ⟨rows.length, by simp [trailer], h.body.append _, ?_, ?_, ?_⟩
  · rw [trailer, boundary_append _ (Nat.le_refl _)]
    exact h.cursor
  · simp [trailer]
  · simp [trailer]

theorem parse_exact {rows : List Row} : parse src = rows ↔ Exact src rows := by
  have trace := tokenize_trace src
  constructor
  · intro eq
    exact ⟨_, _, trace, (Build.runs_iff trace).mpr rfl, eq.symm⟩
  · rintro ⟨ts, body, tokens, run, rfl⟩
    cases trace.unique tokens
    exact congrArg (trailer src.length) ((Build.runs_iff trace).mp run)

theorem exact_unique (src : Source) : ∃! rows, Exact src rows :=
  ⟨parse src, parse_exact.mp rfl, fun _ h => (parse_exact.mpr h).symm⟩

theorem parse_properties (src : Source) :
    File (parse src) src.length ∧ (parse src).flatMap Row.tokens = tokenize src ∧
      (parse src).length ≤ 3 * src.length + 2 := by
  obtain ⟨ready, bound, tokens⟩ := Build.walk_trace (tokenize_trace src)
    (.empty src.length) (Nat.le_refl _) (tokenize src) (componentEnds (tokenize src)) 0
  obtain ⟨valid, projection, count⟩ := ready.drain false
  refine ⟨trailer_file valid, ?_, ?_⟩
  · simp only [parse, trailer, Build.finish, List.flatMap_append, projection,
      List.flatMap_cons, List.flatMap_nil, eofRow, rootRow, Row.tokens]
    exact tokens
  · simp only [parse, trailer, Build.finish, List.length_append, count]
    exact Nat.add_le_add_right bound 2

theorem parse_lossless (src : Source) :
    ((parse src).flatMap Row.tokens).flatMap (Token.bytes src) = src := by
  rw [(parse_properties src).2.1]
  exact (tokenize_trace src).lossless

theorem parse_tree (src : Source) :
    ∃ body, ∀ v, Tree src v ↔ v = stylesheet src.length body := by
  obtain ⟨body, iff⟩ := (parse_properties src).1.interpret
  refine ⟨body, fun v => ⟨?_, fun eq => ⟨_, parse_exact.mp rfl, (iff v).mpr eq⟩⟩⟩
  rintro ⟨rows, valid, means⟩
  rw [← parse_exact.mpr valid] at means
  exact (iff v).mp means

theorem tree_unique (src : Source) : ∃! v, Tree src v := by
  obtain ⟨body, iff⟩ := parse_tree src
  exact ⟨stylesheet src.length body, (iff _).mpr rfl, fun _ h => (iff _).mp h⟩

theorem Tree.encode {v : View} (tree : Tree src v) :
    v.rows 0 = parse src ∧ v.tokens = tokenize src ∧ v.tokens.flatMap (Token.bytes src) = src := by
  obtain ⟨rows, valid, means⟩ := tree
  rw [← parse_exact.mpr valid] at means
  rw [← means.full.1, ← means.full.2]
  exact ⟨rfl, (parse_properties src).2.1, parse_lossless src⟩

end Spec.CSS
