import Proofs.TypeScript.Parser.BindCut
import Proofs.TypeScript.Parser.Committed

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

def eofReply (src : Source) (mode : Mode) (pos : Nat) : Reply Node :=
  match scan src pos .normal mode with
  | .error d => .fail (.lexical d)
  | .ok t =>
    if t.kind = .eof then .hit (.mk t.span .endOfFileToken) t.span.stop { tokens := [t] }
    else .fail (.syntaxError t.span.start)

theorem parse_eq (src : Source) (mode : Mode) (depth : Nat) :
    Initial.parse src mode depth =
      match validateUtf8 src 0 with
      | some d => .fail (.lexical d)
      | none =>
        bindReply (cutReply 0 (run grammar src depth .file (.root mode) 0)) fun stmts q =>
        bindReply (eofReply src mode q) fun eof stop =>
        finishFile src (.mk ⟨0, stop⟩ (.sourceFile stmts eof)) stop {} := by
  unfold Initial.parse runFile
  cases validateUtf8 src 0 <;> try rfl
  cases run grammar src depth .file (.root mode) 0 with
  | fail reason => cases reason <;> rfl
  | hit stmts q tr =>
    cases hs : scan src q .normal mode with
    | error => simp [bindReply, cutReply, eofReply, hs]
    | ok t =>
      by_cases he : t.kind = .eof <;> simp [bindReply, cutReply, eofReply, hs, he, finishFile]
      split <;> simp [Derivation.append]

theorem parse_ne_miss (src : Source) (mode : Mode) (depth : Nat) :
    Initial.parse src mode depth ≠ .fail .miss := by
  rw [parse_eq]
  split
  · simp
  apply bindReply_ne_miss (cut_ne_miss _ _)
  intro stmts q
  apply bindReply_ne_miss
  · unfold eofReply
    split
    · simp
    · split <;> simp
  · intro eof stop
    unfold finishFile
    split <;> simp

end seedbed_typescript.parser.file
