import Spec.TypeScript.Full.FileSelection

namespace Spec.TypeScript.Full

variable {src : Source} {kind : FileKind} {again : Bool} {pos stop : Nat}
  {cursor : FileCursor src kind} {items : List (FileElement src kind)} {eof : Token}

theorem Picks.segment (h : Picks again pos cursor items stop eof) :
    Initial.Segment src kind.mode pos stop (items.flatMap fun e => e.trace.tokens) := by
  induction h with
  | finish hs _ =>
    have hb := (Initial.scan_valid hs).1.1.bounds
    exact .empty (Nat.le_trans hb.1 hb.2)
  | @cons _ _ e _ _ _ _ start _ ih =>
    rw [← start]
    exact e.segment.append ih

theorem Picks.scannedEof (h : Picks again pos cursor items stop eof) :
    Initial.scan src stop .normal kind.mode = .ok eof ∧ eof.kind = .eof := by
  induction h with
  | finish hs he => exact ⟨hs, he⟩
  | cons _ _ _ ih => exact ih

theorem Selected.replay (s : Selected again pos cursor) :
    Initial.replay src pos (((s.items.flatMap fun e => e.trace.tokens) ++ [s.eof]).map Token.goal)
      kind.mode = some ((s.items.flatMap fun e => e.trace.tokens) ++ [s.eof]) :=
  s.valid.segment.finish s.valid.scannedEof.1 s.valid.scannedEof.2

theorem Selected.rebuild (s : Selected again 0 cursor) :
    Spec.TypeScript.rebuild src ((s.items.flatMap fun e => e.trace.tokens) ++ [s.eof]) = src :=
  Initial.replay_rebuild s.replay

end Spec.TypeScript.Full
