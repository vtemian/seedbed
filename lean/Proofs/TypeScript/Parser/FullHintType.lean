import Proofs.TypeScript.Parser.FullHintLookup
import Proofs.TypeScript.Parser.FullSourceHintFold
import Spec.TypeScript.Full.HintOutcome
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

def ProbePost (src : Source) (d : Nat) (expected : Bool) :
    core.result.Result Bool dispatch.StageError → Prop
  | .Ok got => got = expected
  | .Err e => Limit src d e

private theorem type_spec (src : Slice U8) (log : trace.Trace) (span : text.Span)
    (q : full.Request) (mode : token.Mode) (kind : Spec.TypeScript.FileKind) (pass : Full.FilePass)
    (hm : kind.mode = specMode mode) (hc : q.context = full.project (pass.context kind))
    (valid : log.Valid) (bound : span.stop.val ≤ log.entries.length)
    (h32 : U32.max < Usize.max) (hp : q.pos.val ≤ (specSource src).length) :
    probe_type src log span q mode ⦃ r => ProbePost (specSource src) q.depth.val
      (Full.hintReply (trace.report (slice log span)).tokens
        (typeRun (specSource src) (Full.ranks.fuel (specSource src)) kind pass q.pos.val)) r ⦄ := by
  rw [probe_type]
  apply WP.spec_bind (full.Parser.empty_spec mode)
  rintro s ⟨sm, h, zero, _, _⟩
  let child := { q with context := { q.context with type_probe := true } }
  have context : child.context = full.project ((pass.context kind).enter .typeProbe) := by
    simp only [child, hc]
    rfl
  have same := (Full.FilePass.context_mode kind pass).trans (hm.trans (congrArg specMode sm.symm))
  step with driver.probe_complete_spec src s child (.Delimited .TypeArguments)
    ((pass.context kind).enter .typeProbe) same context h h32 as ⟨r, t, result⟩
  change dispatch.CompletePost (dispatch.DelimitedValue (specSource src)) s r t
    (typeRun (specSource src) q.depth.val kind pass q.pos.val) at result
  obtain ⟨answer, rfl, ext, post⟩ := result
  cases answer with
  | Ok value =>
    simp only [dispatch.liftParsed]
    obtain ⟨args, stop, tr, read, _, seen⟩ := post
    have empty : s.log.entries = [] := by simp [trace.Trace.entries, zero]
    have marked := trace.Trace.fresh_seen (s := s.log) (t := t.log) (tr := tr) empty seen
    apply WP.spec_bind (imported_spec t.log ext.2.1)
    intro got eq
    rw [WP.spec_ok, ProbePost, eq, marked]
    unfold typeRun
    rw [Full.completedHintProbe hp read (by simp)]
    rfl
  | Err err =>
    simp only [dispatch.liftParsed]
    cases err with
    | TooLarge =>
      rw [WP.spec_ok]
      exact Limit.capacity t ext.2.1 post
    | Exhausted =>
      rw [WP.spec_ok]
      exact Limit.exhausted (kind := kind) (pass := pass) hp post
    | Miss =>
      rw [WP.spec_ok, ProbePost]
      unfold typeRun
      rw [Full.completedHintProbe hp post.2 (by simp)]
      rfl
    | Lexical issue =>
      rw [WP.spec_ok, ProbePost]
      unfold typeRun
      rw [Full.completedHintProbe hp post (by simp)]
      rfl
    | SyntaxError offset =>
      apply WP.spec_bind (import_dot_spec log span offset valid bound)
      intro got eq
      rw [WP.spec_ok, ProbePost]
      unfold typeRun
      rw [Full.completedHintProbe hp post (by simp)]
      exact eq

theorem probe_spec (src : Slice U8) (batch : Batch) (span : text.Span)
    (q : full.Request) (pass : Full.FilePass)
    (hc : q.context = full.project (pass.context batch.kind.spec))
    (valid : batch.log.Valid) (bound : span.stop.val ≤ batch.log.entries.length)
    (h32 : U32.max < Usize.max) :
    probe src batch span q ⦃ r => ProbePost (specSource src) q.depth.val
      (Full.hintAt (specSource src) (pass.context batch.kind.spec)
        (trace.report (slice batch.log span)).tokens q.pos.val) r ⦄ := by
  rw [probe]
  apply WP.spec_bind (file.mode_spec batch.kind)
  intro mode same
  apply WP.spec_bind (scanner.scan_correct src q.pos .TypeDelimiter mode)
  intro result read
  simp only [specGoal, ← same] at read
  rw [Full.hintAt, Full.FilePass.context_mode, ← read]
  cases result with
  | Err => exact (WP.spec_ok _).mpr rfl
  | Ok t =>
    have peek : Initial.scan (specSource src) q.pos.val .typeDelimiter batch.kind.spec.mode =
        .ok (specToken t) := read.symm
    have range := (Initial.scan_valid peek).1.1.bounds
    simp only [kind_ne, Std.bind_ok, specScan, show specTokenKind .Less = .less by rfl,
      show specTokenKind t.kind = (specToken t).kind by rfl]
    by_cases opens : (specToken t).kind = .less
    · simp only [opens, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true, Bool.true_and]
      exact type_spec src batch.log span q mode batch.kind.spec pass same hc valid bound h32
        (Nat.le_trans range.1 range.2)
    · simp [opens, ProbePost]

end seedbed_typescript.parser.full.file_hints
