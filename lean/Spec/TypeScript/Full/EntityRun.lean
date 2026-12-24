import Spec.TypeScript.Full.QualifiedRun
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def entityFinish (src : Source) (ctx : Context) (pos : Nat) (head : Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then
      .hit head t.span.stop ⟨[t], [⟨.entity_name, "type_dot", pos, t.span.stop⟩]⟩
    else .hit head pos {}

def entityRest (src : Source) (ctx : Context) (pos d : Nat) (head : Node) (fuel : Nat) :
    Reply Node :=
  match gather (fun q => markReply .entity_name "qualified" q
      (run grammar src d .qualified_name ctx q)) pos fuel with
  | .fail reason => .fail reason
  | .hit names next tr =>
    prependReply tr (entityFinish src ctx next (names.foldl (Node.qualify ctx) head))

def entityNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match run grammar src d .identifier_or_keyword ctx pos with
  | .fail reason => .fail reason
  | .hit head next first =>
    prependReply { first with marks := ⟨.entity_name, "head", pos, next⟩ :: first.marks }
      (entityRest src ctx next d head (src.length - next + 1))

variable {src : Source} {ctx : Context} {pos d stop fuel : Nat} {head value : Node} {tr : Derivation}

theorem entityPart_progress (hit : run grammar src d .qualified_name ctx pos = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have le : pos ≤ src.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      rw [run_qualified_name, qualifiedNameReply] at hit
      split at hit
      · contradiction
      next dot hs =>
        have bounds := (scan_valid hs).1.1.bounds
        exact Nat.le_trans bounds.1 bounds.2
  exact Ranks.run_progress grammar_checked (r := .qualified_name) rfl le hit

theorem entityPart_remaining (bound : src.length - pos < fuel + 1)
    (hit : run grammar src d .qualified_name ctx pos = .hit value stop tr) :
    src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := entityPart_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

theorem entityRest_succ (fuel : Nat) :
    entityRest src ctx pos d head (fuel + 1) =
      match run grammar src d .qualified_name ctx pos with
      | .fail .miss => entityFinish src ctx pos head
      | .fail reason => .fail reason
      | .hit right next first =>
        prependReply { first with marks := ⟨.entity_name, "qualified", pos, next⟩ :: first.marks }
          (entityRest src ctx next d (Node.qualify ctx head right) fuel) := by
  rw [entityRest, gather]
  cases h : run grammar src d .qualified_name ctx pos with
  | fail reason =>
    cases reason <;> try rfl
    change prependReply {} (entityFinish src ctx pos head) = _
    cases entityFinish src ctx pos head <;> rfl
  | hit right next first =>
    have progress := (entityPart_progress h).1
    have marked : markReply .entity_name "qualified" pos (.hit right next first) =
        .hit right next { first with marks :=
          ⟨.entity_name, "qualified", pos, next⟩ :: first.marks } := rfl
    simp only [marked, ite_eq_right (Nat.not_le_of_lt progress), entityRest]
    cases gather (fun q => markReply .entity_name "qualified" q
        (run grammar src d .qualified_name ctx q)) next fuel with
    | fail => rfl
    | hit names last rest =>
      simp only [List.foldl_cons]
      cases entityFinish src ctx last (names.foldl (Node.qualify ctx) (Node.qualify ctx head right))
        <;> simp [prependReply, Derivation.append]

theorem entityFinish_committed : entityFinish src ctx pos head ≠ .fail .miss := by
  unfold entityFinish
  split
  · simp
  split <;> simp

theorem entityRest_committed : entityRest src ctx pos d head fuel ≠ .fail .miss := by
  induction fuel generalizing pos head with
  | zero => simp [entityRest, gather]
  | succ fuel ih =>
    rw [entityRest_succ]
    cases run grammar src d .qualified_name ctx pos with
    | fail reason =>
      cases reason
      case miss => exact entityFinish_committed
      all_goals simp
    | hit right next first =>
      dsimp only
      cases h : entityRest src ctx next d (Node.qualify ctx head right) fuel with
      | hit => simp [prependReply]
      | fail reason =>
        cases reason <;> simp [prependReply]
        exact ih (pos := next) (head := Node.qualify ctx head right) h

theorem run_entity_name (d : Nat) :
    run grammar src (d + 1) .entity_name ctx pos = entityNameReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos entityName = _
  rw [entityName, eval_mapWithContext, eval, eval_tag, ite_eq_left (by rfl), eval_ref,
    entityNameReply]
  cases run grammar src d .identifier_or_keyword ctx pos with
  | fail => rfl
  | hit first q tr =>
    dsimp only [markReply]
    rw [eval, eval_many]
    have active : enabled .entity_name ⟨"qualified", by decide⟩ ctx = true := rfl
    simp only [eval_tag, ite_eq_left active, eval_ref, entityRest]
    cases hg : gather (fun p => markReply .entity_name "qualified" p
        (run grammar src d .qualified_name ctx p)) q (src.length - q + 1) with
    | fail => rfl
    | hit names last rest =>
      have miss := (gather_hit_iff.mp hg).2.last_miss
      have hm : run grammar src d .qualified_name ctx last = .fail .miss := by
        cases hq : run grammar src d .qualified_name ctx last <;> simp [markReply, hq] at miss
        rw [miss]
      dsimp only
      rw [eval_opt, eval_tag, ite_eq_left (by rfl)]
      cases hs : scan src last .normal ctx.mode with
      | error => simp [tok, eval, hs, markReply, optReply, entityFinish, prependReply]
      | ok dot =>
        by_cases hd : dot.kind = .dot
        · cases d with
          | zero => cases hm
          | succ d =>
            obtain ⟨next, ht, hk⟩ := afterDot (call := run grammar src d) hm hs hd
            simp [tok, nextKind, eval, hs, hd, ht, hk, markReply, optReply, entityFinish,
              prependReply, Derivation.append]
        · simp [tok, eval, hs, hd, markReply, optReply, entityFinish, prependReply,
            Derivation.append]

end Spec.TypeScript.Full
