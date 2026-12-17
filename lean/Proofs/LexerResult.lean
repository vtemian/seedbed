import Aeneas
import SeedbedPython.Funs
open Aeneas.Std

namespace seedbed_python.lexer

def afterLex (out : core.result.Result Unit error.LexError × Lexer) :
    core.result.Result Lexer error.LexError :=
  match out.1 with
  | .Ok _ => .Ok out.2
  | .Err e => .Err e

@[simp]
theorem afterLex_ok (u : Unit) (st : Lexer) :
    afterLex (.Ok u, st) = .Ok st := rfl

@[simp]
theorem afterLex_err (e : error.LexError) (st : Lexer) :
    afterLex (.Err e, st) = .Err e := rfl

end seedbed_python.lexer
