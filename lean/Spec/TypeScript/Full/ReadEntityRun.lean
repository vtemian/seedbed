import Spec.TypeScript.Full.ReadQualifiedRun
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.EntityRun

namespace Spec.TypeScript.Full.Read

open Initial

def entityFinish (src : Input) (ctx : Context) (pos : Nat) (head : Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then
      .hit head t.span.stop ⟨[t], [⟨.entity_name, "type_dot", pos, t.span.stop⟩]⟩
    else .hit head pos {}

def entityRest (src : Input) (ctx : Context) (pos d : Nat) (head : Node) (fuel : Nat) :
    Reply Node :=
  match gather (fun q => markReply .entity_name "qualified" q
      (Read.run grammar src d .qualified_name ctx q)) pos fuel with
  | .fail reason => .fail reason
  | .hit names next tr =>
    prependReply tr (entityFinish src ctx next (names.foldl (Node.qualify ctx) head))

def entityNameReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Read.run grammar src d .identifier_or_keyword ctx pos with
  | .fail reason => .fail reason
  | .hit head next first =>
    prependReply { first with marks := ⟨.entity_name, "head", pos, next⟩ :: first.marks }
      (entityRest src ctx next d head (src.bytes.length - next + 1))

variable {src : Input} {ctx : Context} {pos d stop fuel : Nat} {head value : Node} {tr : Derivation}

theorem entityPart_progress (hit : Read.run grammar src d .qualified_name ctx pos = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have le : pos ≤ src.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      rw [run_qualified_name, qualifiedNameReply] at hit
      split at hit
      · contradiction
      next dot hs =>
        have bounds := (Read.scan_valid (src := src) (mode := ctx.mode)
          (pos := pos) (goal := .normal) (t := dot) hs).1.1.bounds
        exact Nat.le_trans bounds.1 bounds.2
  exact Read.run_progress grammar_checked (r := .qualified_name) rfl le hit

theorem entityPart_remaining (bound : src.length - pos < fuel + 1)
    (hit : Read.run grammar src d .qualified_name ctx pos = .hit value stop tr) :
    src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := entityPart_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

theorem entityRest_succ (fuel : Nat) :
    entityRest src ctx pos d head (fuel + 1) =
      match Read.run grammar src d .qualified_name ctx pos with
      | .fail .miss => entityFinish src ctx pos head
      | .fail reason => .fail reason
      | .hit right next first =>
        prependReply { first with marks := ⟨.entity_name, "qualified", pos, next⟩ :: first.marks }
          (entityRest src ctx next d (Node.qualify ctx head right) fuel) := by
  rw [entityRest, gather]
  cases h : Read.run grammar src d .qualified_name ctx pos with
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
        (Read.run grammar src d .qualified_name ctx q)) next fuel with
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
    cases Read.run grammar src d .qualified_name ctx pos with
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

private theorem afterDot {dot : Token}
    (miss : Read.run grammar src (d + 1) .qualified_name ctx pos = .fail .miss)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dot)
    (hk : dot.kind = .dot) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal = .ok t ∧
      t.kind = .less := by
  rw [run_qualified_name, qualifiedNameReply, hs] at miss
  simp only [ite_eq_left hk] at miss
  cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
  | error => rw [ht] at miss; contradiction
  | ok t =>
    refine ⟨t, rfl, ?_⟩
    by_cases h : t.kind = .less
    · exact h
    rw [ht] at miss
    simp only [ite_eq_right h] at miss
    cases hp : qualifiedPropertyReply ctx dot.span.stop t
        (Read.run grammar src d .property_access ctx dot.span.stop) with
    | fail why =>
      rw [hp, dotFinish] at miss
      cases miss
      exact False.elim (qualifiedProperty_committed _ _ hp)
    | hit => rw [hp, dotFinish] at miss; contradiction

theorem run_entity_name (d : Nat) :
    Read.run grammar src (d + 1) .entity_name ctx pos = entityNameReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos entityName = _
  rw [entityName, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    entityNameReply]
  cases Read.run grammar src d .identifier_or_keyword ctx pos with
  | fail => rfl
  | hit first q tr =>
    dsimp only [markReply]
    rw [Doc.eval, Doc.eval_many]
    have active : enabled .entity_name ⟨"qualified", by decide⟩ ctx = true := rfl
    simp only [Doc.eval_tag, ite_eq_left active, Doc.eval_ref, entityRest]
    cases hg : gather (fun p => markReply .entity_name "qualified" p
        (Read.run grammar src d .qualified_name ctx p)) q (src.bytes.length - q + 1) with
    | fail => rfl
    | hit names last rest =>
      have miss := (gather_hit_iff.mp hg).2.last_miss
      have hm : Read.run grammar src d .qualified_name ctx last = .fail .miss := by
        cases hq : Read.run grammar src d .qualified_name ctx last <;> simp [markReply, hq] at miss
        rw [miss]
      dsimp only
      rw [Doc.eval_opt, Doc.eval_tag, ite_eq_left (by rfl)]
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes last .normal with
      | error => simp [tok, Doc.eval, hs, markReply, optReply, entityFinish, prependReply]
      | ok dot =>
        by_cases hd : dot.kind = .dot
        · cases d with
          | zero => cases hm
          | succ d =>
            obtain ⟨next, ht, hk⟩ := afterDot hm hs hd
            simp [tok, nextKind, Doc.eval, hs, hd, ht, hk, markReply, optReply, entityFinish,
              prependReply, Derivation.append]
        · simp [tok, Doc.eval, hs, hd, markReply, optReply, entityFinish, prependReply,
            Derivation.append]

end Spec.TypeScript.Full.Read
