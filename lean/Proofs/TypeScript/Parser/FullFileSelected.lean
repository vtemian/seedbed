import Proofs.TypeScript.Parser.FullFileCursorAdvance
import Spec.TypeScript.Full.SourceFile
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

abbrev Output := core.result.Result Selected dispatch.StageError

def priorLog (x : Selected) := (x.prior.map Prod.fst).getD x.state.log

structure Represents (src : Source) (kind : file.FileKind) (old : full.Parser)
    (entries : List file.FirstElement) (decision : Option (Option Bool)) (out : Selected)
    (rows : List (Full.FileElement src kind.spec)) (stop : Nat) (eof : Token) : Prop where
  fileKind : out.kind = kind
  mode : kind.spec.mode = specMode out.state.mode
  log : out.state.log.Valid
  oldNodes : old.nodes.val <+: out.state.nodes.val
  original : priorLog out = old.log
  choice : out.prior.map Prod.snd = decision
  entriesEq : out.first.val = entries
  statements : full.ItemsRel src out.state out.statements
    ⟨⟨0, stop⟩, rows.map Full.FileElement.node, false⟩ stop
  eofSpan : eof.span = specSpan out.eof
  trace : out.state.log.tokens.map specToken =
    (rows.flatMap fun x => x.trace.tokens) ++ [eof]

def Answer (src : Source) (kind : file.FileKind) (old : full.Parser)
    (entries : List file.FirstElement) (d : Nat) (decision : Option (Option Bool))
    (before : List (Full.FileElement src kind.spec))
    (rows : Except Initial.Failure (Full.PickedFile src kind.spec)) : Output → Prop
  | .Err why => Problem src d rows why
  | .Ok out => ∃ xs stop eof, rows = .ok (xs, stop, eof) ∧
      Represents src kind old entries decision out (before ++ xs) stop eof

theorem Answer.unshift {src : Source} {kind : file.FileKind} {old : full.Parser} {entries}
    {d : Nat} {decision : Option (Option Bool)} {before : List (Full.FileElement src kind.spec)}
    {item : Full.FileElement src kind.spec} {rows : Except Initial.Failure (Full.PickedFile src kind.spec)}
    {out : Output} (h : Answer src kind old entries d decision (before ++ [item]) rows out) :
    Answer src kind old entries d decision before (Full.addSelection item rows) out := by
  cases out with
  | Err err =>
    rcases h with limit | ⟨e, why, eq, syn, he⟩
    · exact .inl limit
    · exact .inr ⟨e, why, eq, syn, by simp [he, Full.addSelection]⟩
  | Ok result =>
    obtain ⟨xs, stop, eof, he, valid⟩ := h
    exact ⟨item :: xs, stop, eof, by simp [he, Full.addSelection], by simpa using valid⟩

theorem statements_eq (xs : alloc.vec.Vec full.NodeId) (stop : Usize) :
    statements xs stop = ok ⟨⟨0#usize, stop⟩, xs, false⟩ := rfl

theorem represents_items {src : Source} {s : full.Parser} {kind : Spec.TypeScript.FileKind}
    {xs : alloc.vec.Vec full.NodeId} {rows : List (Full.FileElement src kind)} {stop : Usize}
    (hi : stop.val ≤ src.length) (ok : full.Resolved src s xs.val (rows.map Full.FileElement.node)) :
    full.ItemsRel src s ⟨⟨0#usize, stop⟩, xs, false⟩
      ⟨⟨0, stop.val⟩, rows.map Full.FileElement.node, false⟩ stop.val :=
  full.Resolved.toItems (items := ⟨⟨0#usize, stop⟩, xs, false⟩) ok (Nat.zero_le _) hi

theorem reparsed_eq (v : Selected) : v.reparsed = ok v.prior.isSome := by
  unfold Selected.reparsed
  cases v.prior <;> rfl

theorem first_replaced_eq (v : Selected) :
    v.first_replaced = ok ((v.prior.map Prod.snd).getD none) := by
  unfold Selected.first_replaced
  cases v.prior with
  | none => rfl
  | some pair => cases pair; rfl

theorem first_trace_spec (v : Selected) : v.first_trace = ok (priorLog v) := by
  unfold Selected.first_trace priorLog
  cases v.prior with
  | none => rfl
  | some pair => cases pair; rfl

end seedbed_typescript.parser.full.file_reparse
