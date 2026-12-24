import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ModuleRightRun

namespace Spec.TypeScript.Full

open Initial

def modulePathEnd (src : Read.Input) (ctx : Context) (pos : Nat) (head : Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then
      .hit head t.span.stop ⟨[t], [⟨.module_reference, "type_dot", pos, t.span.stop⟩]⟩
    else .hit head pos {}

def modulePathRest (src : Read.Input) (ctx : Context) (pos d : Nat) (head : Node) (fuel : Nat) :
    Reply Node :=
  match gather (fun q => moduleDotReply src ctx q d) pos fuel with
  | .fail reason => .fail reason
  | .hit names next tr =>
    prependReply tr (modulePathEnd src ctx next (names.foldl (Node.qualify ctx) head))

def modulePathReply (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match moduleNameReply src ctx pos d with
  | .fail reason => .fail reason
  | .hit head next first =>
    prependReply {first with marks := ⟨.module_reference, "name", pos, next⟩ :: first.marks}
      (modulePathRest src ctx next d head (src.bytes.length - next + 1))

variable {src : Read.Input} {ctx : Context} {pos d stop fuel : Nat} {head value : Node}
  {tr : Derivation} {extra : Rule → Bool}

theorem modulePathRest_succ (fuel : Nat) :
    modulePathRest src ctx pos d head (fuel + 1) =
      match moduleDotReply src ctx pos d with
      | .fail .miss => modulePathEnd src ctx pos head
      | .fail reason => .fail reason
      | .hit right next first =>
        prependReply first (modulePathRest src ctx next d (Node.qualify ctx head right) fuel) := by
  rw [modulePathRest, gather]
  cases h : moduleDotReply src ctx pos d with
  | fail reason =>
    cases reason <;> try rfl
    change prependReply {} (modulePathEnd src ctx pos head) = _
    cases modulePathEnd src ctx pos head <;> rfl
  | hit right next first =>
    have progress := (moduleDot_progress h).1
    simp only [ite_eq_right (Nat.not_le_of_lt progress), modulePathRest]
    cases gather (fun q => moduleDotReply src ctx q d) next fuel with
    | fail => rfl
    | hit names last rest =>
      simp only [List.foldl_cons]
      cases modulePathEnd src ctx last (names.foldl (Node.qualify ctx) (Node.qualify ctx head right))
        <;> simp [prependReply, Derivation.append]

theorem modulePathRest_committed : modulePathRest src ctx pos d head fuel ≠ .fail .miss := by
  induction fuel generalizing pos head with
  | zero => simp [modulePathRest, gather]
  | succ fuel ih =>
    rw [modulePathRest_succ]
    cases moduleDotReply src ctx pos d with
    | fail reason =>
      cases reason
      case miss =>
        change modulePathEnd src ctx pos head ≠ .fail .miss
        unfold modulePathEnd
        split
        · simp
        · split <;> simp
      all_goals simp
    | hit right next first =>
      dsimp only
      cases h : modulePathRest src ctx next d (Node.qualify ctx head right) fuel with
      | hit => simp [prependReply]
      | fail reason =>
        cases reason <;> simp [prependReply]
        exact ih (pos := next) (head := Node.qualify ctx head right) h

private theorem rest_bounds {start : Nat} (lo : start ≤ head.span.stop) (cursor : head.span.stop = pos)
    (hi : pos ≤ src.bytes.length) (hit : modulePathRest src ctx pos d head fuel = .hit value stop tr) :
    start ≤ value.span.stop ∧ value.span.stop ≤ stop ∧ stop ≤ src.bytes.length := by
  induction fuel generalizing pos head tr with
  | zero => cases hit
  | succ fuel ih =>
    rw [modulePathRest_succ] at hit
    cases part : moduleDotReply src ctx pos d with
    | fail why =>
      rw [part] at hit
      cases why <;> try contradiction
      change modulePathEnd src ctx pos head = .hit value stop tr at hit
      unfold modulePathEnd at hit
      split at hit
      · contradiction
      next t ht =>
        split at hit
        · cases hit; exact ⟨lo, by rw [cursor]; exact (Read.scan_valid (src := src) ht).1.1.bounds⟩
        · cases hit; exact ⟨lo, Nat.le_of_eq cursor, hi⟩
    | hit right next first =>
      rw [part] at hit
      have advance := moduleDot_progress part
      have span := (moduleDot_bounds part).2.1
      cases tail : modulePathRest src ctx next d (Node.qualify ctx head right) fuel with
      | fail => simp [tail, prependReply] at hit
      | hit node last rest =>
        simp only [tail, prependReply] at hit
        cases hit
        exact ih (head := Node.qualify ctx head right)
          (by change start ≤ right.span.stop; rw [span]; exact Nat.le_trans (cursor ▸ lo) (Nat.le_of_lt advance.1))
          span advance.2 tail

theorem modulePath_bounds (hit : modulePathReply src ctx pos d = .hit value stop tr) :
    pos ≤ value.span.stop ∧ value.span.stop ≤ stop ∧ stop ≤ src.bytes.length := by
  rw [modulePathReply] at hit
  cases h : moduleNameReply src ctx pos d with
  | fail => rw [h] at hit; contradiction
  | hit n q first =>
    have hs := moduleName_bounds h
    cases rest : modulePathRest src ctx q d n (src.bytes.length - q + 1) with
    | fail => simp [h, rest, prependReply] at hit
    | hit v p middle =>
      simp only [h, rest, prependReply] at hit
      cases hit
      exact rest_bounds (by rw [hs.2.1]; exact hs.1) hs.2.1 hs.2.2 rest

theorem run_incremental_module_reference (d : Nat) (on : extra .module_reference = true) :
    Read.run (incremental extra) src (d + 1) .module_reference ctx pos =
      choiceReply (markReply .module_reference "external" pos
        (Read.run (incremental extra) src d .external_module_reference ctx pos))
        (modulePathReply src ctx pos d) := by
  rw [Read.incremental_step (body := moduleReference) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleReference = _
  rw [moduleReference, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  apply congrArg (choiceReply _)
  rw [Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), eval_moduleName (src := src), modulePathReply]
  cases moduleNameReply src ctx pos d with
  | fail => rfl
  | hit first q tr =>
    dsimp only [markReply]
    rw [Doc.eval, Doc.eval_many]
    have same := fun p => eval_moduleDot (extra := extra) (d := d) (ctx := ctx) (src := src) (pos := p)
    unfold moduleDot at same
    simp only [same, modulePathRest]
    cases hg : gather (fun p => moduleDotReply src ctx p d) q (src.bytes.length - q + 1) with
    | fail => rfl
    | hit names last rest =>
      have miss := (gather_hit_iff.mp hg).2.last_miss
      dsimp only
      rw [Doc.eval_opt, Doc.eval_tag, ite_eq_left (by rfl)]
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes last .normal with
      | error => simp [tok, Doc.eval, hs, markReply, optReply, modulePathEnd, prependReply]
      | ok dot =>
        by_cases hd : dot.kind = .dot
        · obtain ⟨next, ht, hk⟩ := module_afterDot miss hs hd
          simp [tok, nextKind, Doc.eval, hs, hd, ht, hk, markReply, optReply, modulePathEnd,
            prependReply, Derivation.append]
        · simp [tok, Doc.eval, hs, hd, markReply, optReply, modulePathEnd, prependReply,
            Derivation.append]

end Spec.TypeScript.Full
