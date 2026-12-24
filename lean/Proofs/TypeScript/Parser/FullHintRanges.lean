import Proofs.TypeScript.Parser.FullFileRelation
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.HintDot
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

def remaining (log : trace.Trace) (stop : Usize) (i : Nat) : List trace.Slot :=
  (log.entries.take stop.val).drop i

abbrev slice (log : trace.Trace) (span : text.Span) :=
  remaining log span.stop span.start.val

theorem remaining_empty (log : trace.Trace) {stop i : Usize} (done : stop.val ≤ i.val) :
    remaining log stop i.val = [] := by
  apply List.drop_eq_nil_of_le
  rw [List.length_take]
  exact (Nat.min_le_left ..).trans done

theorem remaining_step (log : trace.Trace) (stop i : Usize) (valid : log.Valid)
    (bound : stop.val ≤ log.entries.length) (more : i.val < stop.val) :
    log.slot i ⦃ r => ∃ x, r = some x ∧
      remaining log stop i.val = x :: remaining log stop (i.val + 1) ⦄ := by
  apply WP.spec_mono (trace.Trace.trace_slot_spec log i valid)
  rintro r rfl
  have inside := Nat.lt_of_lt_of_le more bound
  have take : i.val < (log.entries.take stop.val).length := by
    rwa [List.length_take, Nat.min_eq_left bound]
  refine ⟨_, List.getElem?_eq_getElem inside, ?_⟩
  rw [remaining, List.drop_eq_getElem_cons take, List.getElem_take]
  rfl

theorem slice_hints {src : Source} {kind : Spec.TypeScript.FileKind} {log : trace.Trace}
    {span : text.Span} (e : Full.FileElement src kind)
    (seen : trace.report (slice log span) = Full.HintReport.ofTrace e.trace) :
    e.hints = Full.hintFinish src (e.pass.context kind) (trace.report (slice log span)).tokens
      (Full.directHints src kind.mode e.node) (trace.stops (slice log span)) := by
  rw [seen]
  exact Full.hints_stops e (trace.stops (slice log span))
    (fun p => by rw [← seen, trace.stops_iff])

theorem import_word_eq (k : token.TokenKind) :
    import_word k = ok (specTokenKind k == TokenKind.kwImport) := by
  cases k <;> rfl

private theorem angle_eq (k : token.TokenKind) :
    angle k = ok (specTokenKind k == TokenKind.less || specTokenKind k == TokenKind.leftShift) := by
  cases k <;> rfl

private theorem add_kind_eq (a b : Bool) (k : token.TokenKind) :
    add_kind (a, b) k = ok (a || specTokenKind k == .kwImport,
      b || (specTokenKind k == .less || specTokenKind k == .leftShift)) := by
  cases a <;> cases b <;> simp [add_kind, import_word_eq, angle_eq]

def flags (a b : Bool) (ts : List Token) : Bool × Bool :=
  (a || ts.any (fun t => t.kind == .kwImport),
   b || ts.any (fun t => t.kind == .less || t.kind == .leftShift))

private theorem candidates_steps (log : trace.Trace) (stop i : Usize) (a b : Bool)
    (valid : log.Valid) (bound : stop.val ≤ log.entries.length) :
    candidates_loop log stop i (a, b) ⦃ r =>
      r = flags a b (trace.report (remaining log stop i.val)).tokens ⦄ := by
  unfold candidates_loop
  split
  · have more : i.val < stop.val := by scalar_tac
    apply WP.spec_bind (remaining_step log stop i valid bound more)
    rintro r ⟨x, rfl, stepEq⟩
    simp only [add_kind_eq, Std.bind_ok]
    step as ⟨j, hj⟩
    apply WP.spec_mono (candidates_steps log stop j _ _ valid bound)
    intro r eq
    simp [eq, hj, stepEq, flags, trace.report, specToken, Bool.or_assoc]
  · rw [WP.spec_ok, remaining_empty log (by scalar_tac)]
    simp [flags, trace.report]
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

theorem candidates_spec (log : trace.Trace) (span : text.Span)
    (valid : log.Valid) (bound : span.stop.val ≤ log.entries.length) :
    candidates log span ⦃ r => r = flags false false (trace.report (slice log span)).tokens ⦄ :=
  candidates_steps log span.stop span.start false false valid bound

end seedbed_typescript.parser.full.file_hints
