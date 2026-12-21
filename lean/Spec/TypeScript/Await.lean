import Spec.TypeScript.Context

namespace Spec.TypeScript.Initial

structure AwaitMark where
  start : Nat
  possible : Bool
  active : Bool
  deriving DecidableEq, Repr

def AwaitMark.candidate (mark : AwaitMark) : Bool := mark.possible && !mark.active

inductive AwaitCursor (α : Type) where
  | done
  | retain (original : α) (rest : List α)
  | reparse (targets : List α)
  deriving DecidableEq, Repr

namespace AwaitCursor

variable {α : Type} (info : α → AwaitMark) (kind : FileKind) (externalModule : Bool)

private def targets (rest : List α) : List α :=
  rest.dropWhile fun a => (info a).candidate

def beginFile : List α → AwaitCursor α
  | [] => .done
  | first :: rest =>
    if kind.reparseAwait externalModule (info first).candidate then .reparse (targets info rest)
    else .retain first rest

def advance : AwaitCursor α → Nat → AwaitCursor α
  | .done, _ => .done
  | .retain _ rest, _ => beginFile info kind externalModule rest
  | .reparse [], _ => .reparse []
  | .reparse (next :: rest), stop =>
    if stop = (info next).start then .retain next rest
    else if stop > (info next).start then .reparse (targets info rest)
    else .reparse (next :: rest)

def context (cursor : AwaitCursor α) : Context :=
  let ctx := Context.forFile kind externalModule
  match cursor with
  | .reparse _ => { ctx with flags.awaitContext := kind.reparseAwait externalModule true }
  | _ => ctx

theorem context_mode (cursor : AwaitCursor α) :
    (context kind externalModule cursor).mode = kind.mode := by cases cursor <;> rfl

theorem context_module (cursor : AwaitCursor α) :
    (context kind externalModule cursor).flags.externalModule = externalModule := by
  cases cursor <;> rfl

theorem begin_await_iff (first : α) (rest : List α) :
    (context kind externalModule (beginFile info kind externalModule (first :: rest))).flags.awaitContext =
        true ↔ externalModule = true ∧ (info first).possible = true ∧
          (info first).active = false ∧ kind.ambient = false := by
  rw [beginFile]
  split <;> rename_i h
  · simp [FileKind.reparseAwait_iff, AwaitMark.candidate, and_assoc] at h
    simp [context, FileKind.reparseAwait, h.1, h.2.1, h.2.2.1, h.2.2.2]
  · simp only [FileKind.reparseAwait_iff, AwaitMark.candidate, Bool.and_eq_true,
      Bool.not_eq_true', and_assoc] at h
    exact iff_of_false Bool.false_ne_true h

theorem resume (next : α) (rest : List α) :
    advance info kind externalModule (.reparse (next :: rest)) (info next).start = .retain next rest := by
  simp [advance]

theorem overshoot (next : α) (rest : List α) (stop : Nat) (h : (info next).start < stop) :
    advance info kind externalModule (.reparse (next :: rest)) stop =
      .reparse (rest.dropWhile fun a => (info a).candidate) := by
  simp [advance, Nat.ne_of_gt h, h, targets]

end AwaitCursor

end Spec.TypeScript.Initial
