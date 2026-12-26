import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullFlowLabels
import Proofs.TypeScript.Check.FullFlowSwitch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack source_file

structure Abrupt.Rel (hits : Abrupt) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  duplicate : hits.duplicate.map specSpan = Full.AbruptCheck.duplicate.run env v
  line : hits.line.map specSpan = Full.AbruptCheck.lineBreak.run env v
  control : hits.control.Rel env v
  labels : hits.labels.Rel env v

theorem jumps_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Abrupt}
    (rel : hits.Rel env v) :
    Implements env v Full.JumpCheck.entries (jumps hits) := by
  have brk := @record_slot env v UNBOUND_BREAK Full.JumpCheck.unboundBreak _
    (by unfold UNBOUND_BREAK; exact Full.JumpCheck.unboundBreak_index) rel.control.jumps.unboundBreak
  have cont := @record_slot env v UNBOUND_CONTINUE Full.JumpCheck.unboundContinue _
    (by unfold UNBOUND_CONTINUE; exact Full.JumpCheck.unboundContinue_index)
    rel.control.jumps.unboundContinue
  have cross := @record_slot env v CROSS_FUNCTION Full.JumpCheck.crossing _
    (by unfold CROSS_FUNCTION; exact Full.JumpCheck.crossing_index) rel.control.jumps.crossing
  have dup := @record_slot env v DUPLICATE_LABEL Full.JumpCheck.duplicate _
    (by unfold DUPLICATE_LABEL; exact Full.JumpCheck.duplicate_index) rel.labels.duplicate
  have target := @record_slot env v BREAK_TARGET Full.JumpCheck.breakTarget _
    (by unfold BREAK_TARGET; exact Full.JumpCheck.breakTarget_index) rel.labels.breakTarget
  have other := @record_slot env v CONTINUE_TARGET Full.JumpCheck.continueTarget _
    (by unfold CONTINUE_TARGET; exact Full.JumpCheck.continueTarget_index) rel.labels.continueTarget
  intro b a previous
  rw [jumps]
  have combined := (brk.append (cont.append (cross.append (dup.append (target.append other))))) previous
  rw [show UNBOUND_BREAK.val = 8 by unfold UNBOUND_BREAK; rfl,
    show UNBOUND_CONTINUE.val = 9 by unfold UNBOUND_CONTINUE; rfl,
    show CROSS_FUNCTION.val = 10 by unfold CROSS_FUNCTION; rfl,
    show DUPLICATE_LABEL.val = 11 by unfold DUPLICATE_LABEL; rfl,
    show BREAK_TARGET.val = 12 by unfold BREAK_TARGET; rfl,
    show CONTINUE_TARGET.val = 13 by unfold CONTINUE_TARGET; rfl] at combined
  exact combined

theorem abrupt_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Abrupt}
    (rel : hits.Rel env v) :
    Implements env v Full.AbruptCheck.entries (abrupt hits) := by
  have dup := @record_slot env v DUPLICATE_DEFAULT Full.AbruptCheck.duplicate _
    (by unfold DUPLICATE_DEFAULT; exact Full.AbruptCheck.duplicate_index) rel.duplicate
  have line := @record_slot env v THROW_LINE_BREAK Full.AbruptCheck.lineBreak _
    (by unfold THROW_LINE_BREAK; exact Full.AbruptCheck.lineBreak_index) rel.line
  have top := @record_slot env v RETURN_OUTSIDE Full.AbruptCheck.outside _
    (by unfold RETURN_OUTSIDE; exact Full.AbruptCheck.outside_index) rel.control.returns.outer
  have block := @record_slot env v STATIC_RETURN Full.AbruptCheck.inStatic _
    (by unfold STATIC_RETURN; exact Full.AbruptCheck.static_index) rel.control.returns.block
  have value := @record_slot env v SETTER_VALUE Full.AbruptCheck.setter _
    (by unfold SETTER_VALUE; exact Full.AbruptCheck.setter_index) rel.control.returns.value
  intro b a previous
  rw [abrupt]
  have combined := (dup.append (line.append (top.append (block.append value)))) previous
  rw [show DUPLICATE_DEFAULT.val = 14 by unfold DUPLICATE_DEFAULT; rfl,
    show THROW_LINE_BREAK.val = 15 by unfold THROW_LINE_BREAK; rfl,
    show RETURN_OUTSIDE.val = 16 by unfold RETURN_OUTSIDE; rfl,
    show STATIC_RETURN.val = 17 by unfold STATIC_RETURN; rfl,
    show SETTER_VALUE.val = 18 by unfold SETTER_VALUE; rfl] at combined
  exact combined

theorem abrupt_candidates_spec {src : Slice U8} {x : SourceFile}
    (all : check_view.Complete (specSource src) x) {h : Handle} {n : Full.Node}
    (node : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    abrupt_candidates src x h info s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [abrupt_candidates]
  apply WP.spec_bind (check.flow.check_switch_using src all node hdr env bytes kind
    (Full.CheckCursor.path fs))
  intro first dup
  apply WP.spec_bind (check.flow.check_throw_using all node hdr env (Full.CheckCursor.path fs))
  intro second line
  apply WP.spec_bind (check.flow.check_control_flow_using src all node path env bytes kind)
  intro control seen
  apply WP.spec_bind (check.flow.check_labels_using src all node path env bytes seen)
  intro labels marked
  exact (WP.spec_ok _).mpr ⟨dup, line, seen, marked⟩

end seedbed_typescript.parser.full.checked
