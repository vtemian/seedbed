import Spec.TypeScript.Full.FileElement
import Spec.TypeScript.Full.ModuleIndicator

namespace Spec.TypeScript.Full

open Initial (AwaitCursor Failure Segment)

abbrev FileCursor (src : Source) (kind : FileKind) := AwaitCursor (FirstElement src kind)

variable {src : Source} {kind : FileKind}

def atToken (t : Token) : Failure → Failure
  | .miss => .syntaxError t.span.start
  | reason => reason

def firstPass (src : Source) (kind : FileKind) (pos : Nat) (hp : pos ≤ src.length) :
    Except Failure (List (FirstElement src kind)) :=
  match Initial.scan src pos .normal kind.mode with
  | .error d => .error (.lexical d)
  | .ok t =>
    if t.kind == .eof then .ok []
    else
      match firstElement kind pos hp with
      | .error reason => .error (atToken t reason)
      | .ok e =>
        match firstPass src kind e.val.item.stop e.val.item.progress.2 with
        | .error reason => .error (atToken t (e.val.diagnostic.getD reason))
        | .ok rest => .ok (e.val :: rest)
termination_by src.length - pos
decreasing_by
  have step := e.val.item.progress
  rw [e.property] at step
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1

def needsReparse (first : List (FirstElement src kind)) : Bool :=
  kind.reparseAwait (fileModuleIndicator src (first.map fun e => e.item.node)).isSome
    (first.any FirstElement.possible)

def firstCursor (first : List (FirstElement src kind)) : FileCursor src kind :=
  AwaitCursor.beginFile FirstElement.mark kind (needsReparse first) first

def nextCursor (again : Bool) (cursor : FileCursor src kind) (stop : Nat) : FileCursor src kind :=
  AwaitCursor.advance FirstElement.mark kind again cursor stop

inductive Pick (again : Bool) : FileCursor src kind → FileElement src kind → Prop where
  | keep {e : FirstElement src kind} {rest} :
    e.diagnostic = none → Pick again (.retain e rest) e.item
  | replace {e : FileElement src kind} {targets} :
    again = true → kind.ambient = false → e.pass = .reparse → Pick again (.reparse targets) e

inductive Picks (again : Bool) :
    Nat → FileCursor src kind → List (FileElement src kind) → Nat → Token → Prop where
  | finish {pos cursor t} :
    Initial.scan src pos .normal kind.mode = .ok t → t.kind = .eof →
    Picks again pos cursor [] pos t
  | cons {pos cursor e rest stop eof} :
    Pick again cursor e → e.start = pos →
    Picks again e.stop (nextCursor again cursor e.stop) rest stop eof →
    Picks again pos cursor (e :: rest) stop eof

structure Selected (again : Bool) (pos : Nat) (cursor : FileCursor src kind) where
  items : List (FileElement src kind)
  stop : Nat
  eof : Token
  valid : Picks again pos cursor items stop eof

def selectElement (again : Bool) (pos : Nat) (hp : pos ≤ src.length) (cursor : FileCursor src kind) :
    Except Failure {e : FileElement src kind // Pick again cursor e ∧ e.start = pos} :=
  match cursor with
  | .done => .error .noProgress
  | .retain e _ =>
    match h : e.diagnostic with
    | some reason => .error reason
    | none =>
      if hs : e.item.start = pos then .ok ⟨e.item, .keep h, hs⟩
      else .error .noProgress
  | .reparse _ =>
    if h : again = true ∧ kind.ambient = false then
      match readElement kind .reparse pos hp with
      | .error reason => .error reason
      | .ok e => .ok ⟨e.val, .replace h.1 h.2 e.property.2, e.property.1⟩
    else .error .noProgress

def selectPass (again : Bool) (pos : Nat) (hp : pos ≤ src.length) (cursor : FileCursor src kind) :
    Except Failure (Selected again pos cursor) :=
  match h : Initial.scan src pos .normal kind.mode with
  | .error d => .error (.lexical d)
  | .ok t =>
    if he : t.kind = .eof then .ok ⟨[], pos, t, .finish h he⟩
    else
      match selectElement again pos hp cursor with
      | .error reason => .error (atToken t reason)
      | .ok e =>
        match selectPass again e.val.stop e.val.progress.2 (nextCursor again cursor e.val.stop) with
        | .error reason => .error reason
        | .ok rest =>
          .ok ⟨e.val :: rest.items, rest.stop, rest.eof, .cons e.property.1 e.property.2 rest.valid⟩
termination_by src.length - pos
decreasing_by
  have step := e.val.progress
  rw [e.property.2] at step
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1

end Spec.TypeScript.Full
