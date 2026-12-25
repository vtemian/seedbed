import Proofs.TypeScript.Parser.DriverProbeQuestion
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

private theorem reserved_eq (k : token.TokenKind) :
    reserved k = ok (Full.probeParameterReserved (specTokenKind k)) := by
  cases k <;> rfl

private theorem stalled_eq (k : token.TokenKind) :
    stalled k = ok (Full.probeParameterStalled (specTokenKind k)) := by
  cases k <;> rfl

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post} {first : Token}

theorem recorded_recovery {log : trace.Trace} {x : token.Token} (ht : t.log.entries = s.log.entries)
    (added : log.entries = t.log.entries ++ [trace.blank x]) :
    groups.recorded s { t with log } { tokens := [specToken x] } := by
  simp [groups.recorded, added, ht]

private theorem Loop.after_groups_none [src.Fresh] (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries)
    (scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.items.span.stop.val .normal = .ok first)
    (eq : read src head ctx = Full.probeParameterAfterGroups src.spec (runAt src head)
      ctx first (.fail .miss)) :
    after_groups src t head none ⦃ k u => Goal src head post k u ⦄ := by
  simp only [after_groups]
  apply WP.spec_bind (reader.scan_doc_spec src head.items.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← l.mode ext, scan] at hs
  cases item with
  | Err => simp [specScan] at hs
  | Ok x =>
    simp only [specScan, ScanResult.ok.injEq] at hs
    subst first
    simp only [Full.probeParameterAfterGroups, Full.probeParameterPrefix, reserved_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl] at eq ⊢
    by_cases word : Full.probeParameterReserved (specTokenKind x.kind) = true
    · simp only [ite_eq_left word] at eq ⊢
      step with trace.Trace.push_entries t.log x ext.2.1 as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, added⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact l.large ext hmax
      have more := full.Extends.append_log (s := t) hv added
      exact l.question_spec (ext.trans more) (recorded_recovery ht added) x.span.stop eq
    simp only [ite_eq_right word, stalled_eq, Std.bind_ok] at eq ⊢
    by_cases stall : Full.probeParameterStalled (specTokenKind x.kind) = true
    case neg =>
      simp only [ite_eq_right stall] at eq ⊢
      exact l.onMiss ext ht eq
    simp only [ite_eq_left stall] at eq ⊢
    step with trace.Trace.push_entries t.log x ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, added⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact l.large ext hmax
    have more := full.Extends.append_log (s := t) hv added
    exact l.skip (comma := none) (ext.trans more) (recorded_recovery ht added) x.span.stop eq

abbrev groupRequest (head : Head) : full.Request :=
  ⟨head.items.span.stop, head.depth, head.context⟩

theorem Loop.groups_spec [src.Fresh] (l : Loop src s head ctx items post) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries)
    (scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.items.span.stop.val .normal = .ok first)
    (eq : read src head ctx = Full.probeParameterAfterGroups src.spec (runAt src head)
      ctx first (groups.read src (groupRequest head) (ctx.enter .parameterModifiers))) :
    (do let k ← groups.begin ⟨head.saved, groupRequest head, .Probe head⟩; ok (k, t))
      ⦃ k u => Goal src head post k u ⦄ := by
  apply groups.begin_spec (q := groupRequest head) (ctx := ctx.enter .parameterModifiers)
  refine ⟨l.mode ext, ?_, ext.2.1, l.wide, l.children, rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    simp [groups.Head.at, l.hc, groups.child]
    rfl
  · intro u more same miss
    rw [miss] at eq
    exact l.after_groups_none (ext.trans more) (same.trans ht) scan eq
  · intro u a v tr more tokens _ hit
    rw [hit] at eq
    have trace : groups.recorded s u tr := by
      unfold groups.recorded
      rw [← ht]
      exact tokens
    exact l.question_spec (ext.trans more) trace a.span.stop eq
  · intro u e more ne reply
    refine l.onError (ext.trans more) ne ?_
    cases e
    case Miss => exact False.elim (ne rfl)
    case TooLarge => exact reply
    all_goals rw [eq, reply]; rfl
  · intro u target more pending
    exact l.onPending (ext.trans more) (by rw [eq, pending]; rfl)

end seedbed_typescript.parser.driver.parameter_probe
