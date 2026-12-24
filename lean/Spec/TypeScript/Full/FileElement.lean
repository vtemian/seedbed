import Spec.TypeScript.EvalTrace
import Spec.TypeScript.Full.AwaitFlag
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial (AwaitCursor AwaitMark Context Derivation Failure Reply Segment)

inductive FilePass where
  | first | reparse
  deriving DecidableEq, Repr

def FilePass.context (kind : FileKind) : FilePass → Context
  | .first => .forFile kind false
  | .reparse => AwaitCursor.context kind true (.reparse ([] : List AwaitMark))

theorem FilePass.context_mode (kind : FileKind) (pass : FilePass) :
    (pass.context kind).mode = kind.mode := by cases pass <;> rfl

theorem FilePass.reparse_context {kind : FileKind} (h : kind.ambient = false) :
    let ctx := FilePass.reparse.context kind
    ctx.flags.awaitContext = true ∧ ctx.flags.externalModule = true ∧ ctx.flags.strict = true := by
  simp [context, AwaitCursor.context, Context.forFile, FileKind.reparseAwait, h]

def elementReply (src : Source) (kind : FileKind) (pass : FilePass) (pos : Nat) : Reply Node :=
  Initial.run grammar src (ranks.fuel src) .statement_list_item (pass.context kind) pos

structure FileElement (src : Source) (kind : FileKind) where
  start : Nat
  stop : Nat
  pass : FilePass
  node : Node
  trace : Derivation
  bound : start ≤ src.length
  parsed : elementReply src kind pass start = .hit node stop trace

variable {src : Source} {kind : FileKind}

theorem FileElement.progress (item : FileElement src kind) :
    item.start < item.stop ∧ item.stop ≤ src.length :=
  Initial.Ranks.run_progress (r := .statement_list_item) grammar_checked rfl item.bound item.parsed

theorem FileElement.segment (item : FileElement src kind) :
    Segment src kind.mode item.start item.stop item.trace.tokens := by
  have h := Initial.run_safe grammar src (ranks.fuel src) .statement_list_item
    (item.pass.context kind) item.start item.bound item.node item.stop item.trace item.parsed
  rwa [FilePass.context_mode] at h

def readElement (kind : FileKind) (pass : FilePass) (pos : Nat) (hp : pos ≤ src.length) :
    Except Failure {e : FileElement src kind // e.start = pos ∧ e.pass = pass} :=
  match h : elementReply src kind pass pos with
  | .fail reason => .error reason
  | .hit n stop tr => .ok ⟨⟨pos, stop, pass, n, tr, hp, h⟩, rfl, rfl⟩

structure FirstElement (src : Source) (kind : FileKind) where
  item : FileElement src kind
  diagnostic : Option Failure
  original : diagnostic = none → item.pass = .first
  retry : ∀ reason, diagnostic = some reason →
    item.pass = .reparse ∧ elementReply src kind .first item.start = .fail reason

def FirstElement.mark (e : FirstElement src kind) : AwaitMark :=
  match e.diagnostic with
  | none => e.item.node.awaitMark src e.item.start
  | some _ => ⟨e.item.start, true, false⟩

def FirstElement.possible (e : FirstElement src kind) : Bool :=
  e.diagnostic.isSome || (e.item.node.kind.passesAwait && e.mark.possible)

theorem FirstElement.retry_candidate (e : FirstElement src kind)
    {reason : Failure} (h : e.diagnostic = some reason) :
    e.mark.candidate = true ∧ e.possible = true := by
  simp [possible, mark, h, AwaitMark.candidate]

def retryable : Failure → Bool
  | .miss | .lexical _ | .syntaxError _ => true
  | .pending _ | .exhausted | .noProgress => false

def firstElement (kind : FileKind) (pos : Nat) (hp : pos ≤ src.length) :
    Except Failure {e : FirstElement src kind // e.item.start = pos} :=
  match h : elementReply src kind .first pos with
  | .hit n stop tr =>
    .ok ⟨⟨⟨pos, stop, .first, n, tr, hp, h⟩, none, fun _ => rfl, by simp⟩, rfl⟩
  | .fail reason =>
    if kind.ambient || !retryable reason then .error reason
    else
      match readElement kind .reparse pos hp with
      | .error _ => .error reason
      | .ok e =>
        .ok ⟨⟨e.val, some reason, by simp, by
          intro error he
          cases he
          exact ⟨e.property.2, by rw [e.property.1]; exact h⟩⟩, e.property.1⟩

end Spec.TypeScript.Full
