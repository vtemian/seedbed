import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  match_stmt : ∀ b, StmtSpec st toks src .match_stmt pattern.parse_match_stmt b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  match_stmt := stub_stmt_spec toks src .match_stmt rfl pattern.parse_match_stmt
    (fun _ _ _ _ => by simp [pattern.parse_match_stmt, not_yet, no_match])

end seedbed_python.parser
