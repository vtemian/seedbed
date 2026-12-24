import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.BinaryStepRun

namespace Spec.TypeScript.Full

open Initial

def binaryRest {r : Rule} (src : Read.Input) (ctx : Context) (ops : List (Infix r))
    (child : Nat → Reply Node) (left : Node) (pos fuel : Nat) : Reply Node :=
  bindReply (gather (binaryStep src ctx ops child) pos fuel) (fun xs stop =>
    .hit (xs.foldl (fun value build => build value) left) stop {})

def binaryLevelReply {r : Rule} (src : Read.Input) (ctx : Context) (pos : Nat)
    (label : Alternative r) (ops : List (Infix r)) (child : Nat → Reply Node) : Reply Node :=
  bindReply (markReply r label.val pos (child pos)) (fun left q =>
    binaryRest src ctx ops child left q (src.bytes.length - q + 1))

variable {r : Rule} {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop fuel : Nat}
  {child : Nat → Reply Node} {ops : List (Infix r)} {op : Infix r} {t : Token} {mode : Mode}
  {left value : Node} {tr : Derivation} {label : Alternative r}

theorem binaryOperator_progress (progress : ArrayProgress src child)
    (hs : Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (selected : ops.find? (fun x => t.kind == x.op.token) = some op)
    (hit : child t.span.stop = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  have picked := List.find?_some selected
  have hk : t.kind = op.op.token := eq_of_beq picked
  have token := Read.scan_progress (src := src) hs (by rw [hk]; exact op.op.token_ne_eof)
  have right := progress token.2 hit
  exact ⟨Nat.lt_trans token.1 right.1, right.2⟩

theorem binaryOperator_remaining (progress : ArrayProgress src child)
    (bound : src.bytes.length - pos < fuel + 1)
    (hs : Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (selected : ops.find? (fun x => t.kind == x.op.token) = some op)
    (hit : child t.span.stop = .hit value stop tr) :
    src.bytes.length - stop < fuel := by
  obtain ⟨lt, le⟩ := binaryOperator_progress progress hs selected hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

private theorem binaryStep_progress {build : Node → Node} (progress : ArrayProgress src child)
    (hit : binaryStep src ctx ops child pos = .hit build stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  unfold binaryStep at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    · contradiction
    next op selected =>
      cases hc : child t.span.stop with
      | fail why => cases why <;> simp [hc, binaryRight, cutReply] at hit
      | hit v q first =>
        rw [hc] at hit
        cases hit
        exact binaryOperator_progress progress hs selected hc

theorem binaryRest_committed : binaryRest src ctx ops child left pos fuel ≠ .fail .miss := by
  unfold binaryRest
  cases hg : gather (binaryStep src ctx ops child) pos fuel with
  | hit => simp [bindReply]
  | fail why =>
    cases why <;> simp [bindReply]
    exact gather_committed hg

private theorem binaryRest_step (progress : ArrayProgress src child) (fuel : Nat) :
    binaryRest src ctx ops child left pos (fuel + 1) =
      match binaryStep src ctx ops child pos with
      | .fail .miss => .hit left pos {}
      | .fail why => .fail why
      | .hit build q first =>
        prependReply first (binaryRest src ctx ops child (build left) q fuel) := by
  rw [binaryRest, gather]
  cases hit : binaryStep src ctx ops child pos with
  | fail why => cases why <;> rfl
  | hit build q first =>
    have lt := (binaryStep_progress progress hit).1
    simp only [ite_eq_right (Nat.not_le_of_lt lt), binaryRest]
    cases gather (binaryStep src ctx ops child) q fuel <;>
      simp [bindReply, prependReply, Derivation.append]

theorem binaryRest_succ (progress : ArrayProgress src child) (fuel : Nat) :
    binaryRest src ctx ops child left pos (fuel + 1) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error d => .fail (.lexical d)
      | .ok t =>
        match ops.find? (fun x => t.kind == x.op.token) with
        | none => .hit left pos {}
        | some op =>
          match cutReply t.span.stop (child t.span.stop) with
          | .fail why => .fail why
          | .hit v q first =>
            prependReply ⟨t :: first.tokens, ⟨r, op.label.val, pos, q⟩ :: first.marks⟩
              (binaryRest src ctx ops child (Node.binary ctx left op.op t.span v) q fuel) := by
  rw [binaryRest_step progress fuel, binaryStep]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases ops.find? (fun x => t.kind == x.op.token) with
    | none => rfl
    | some op =>
      dsimp only [binaryRight]
      cases child t.span.stop with
      | fail why => cases why <;> rfl
      | hit => rfl

theorem binaryLevelReply_hit (hit : child pos = .hit left stop tr) :
    binaryLevelReply src ctx pos label ops child =
      prependReply { tr with marks := ⟨r, label.val, pos, stop⟩ :: tr.marks }
        (binaryRest src ctx ops child left stop (src.bytes.length - stop + 1)) := by
  simp only [binaryLevelReply, hit, markReply, bindReply]
  cases binaryRest src ctx ops child left stop (src.bytes.length - stop + 1) <;> rfl

theorem binaryLevelReply_fail {why : Failure} (miss : child pos = .fail why) :
    binaryLevelReply src ctx pos label ops child = .fail why := by
  rw [binaryLevelReply, miss]
  rfl

theorem eval_binaryLevel {operand : Body r Node} {first : Infix r} {rest : List (Infix r)}
    (head : enabled r label ctx = true)
    (active : (first :: rest).all (fun op => op.plain ctx) = true) :
    Doc.eval src.entry src.bytes call ctx pos (binaryLevel label operand first rest) =
      binaryLevelReply src ctx pos label (first :: rest) (fun p => Doc.eval src.entry src.bytes call ctx p operand) := by
  rw [binaryLevel, Doc.eval_foldLeft, Doc.eval_tag, ite_eq_left head]
  simp only [Doc.eval_many, eval_binaryTails (src := src) operand first rest active, binaryLevelReply, binaryRest]

end Spec.TypeScript.Full
