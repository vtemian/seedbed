import Proofs.Lexical.StackEnd
import Spec.Lexical.Tokens
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv)

def colOf (c : indentation.Column) : Column := ⟨c.tab_to_eight.val, c.tab_as_one.val⟩

def indentsOf (st : Lexer compact) : List Column :=
  colOf st.indent :: (st.outer_indents.val.take st.levels.val).reverse.map colOf

def abs (st : Lexer compact) : State :=
  ⟨st.pos.val, indentsOf st, stack st, st.at_line_start, st.line_has_token, specPacked st.tokens⟩

def leadOf (sc : indentation.Scan) : Leading :=
  ⟨sc.«end».val, sc.line.val, colOf sc.column, sc.joined.val⟩

def IndentInv (st : Lexer compact) : Prop :=
  st.levels.val ≤ st.outer_indents.val.length ∧
  (indentsOf st).getLast? = some Column.zero ∧
  ∀ c ∈ (indentsOf st).dropLast, 0 < c.tab_to_eight

def Steps : core.result.Result (Lexer compact) error.LexError → Except LexError State → Prop
  | .Ok st, .ok sp => abs st = sp ∧ StackInv st ∧ IndentInv st
  | .Err e, .error e' => specErr e = e'
  | _, _ => False

def specCheck : core.result.Result Unit error.LexError → Option LexError
  | .Ok _ => none
  | .Err e => some (specErr e)

def shiftErr (k : Nat) : LexError → LexError
  | .UnexpectedByte o => .UnexpectedByte (k + o)
  | .NullByte o => .NullByte (k + o)
  | .UnsupportedEncoding o => .UnsupportedEncoding o
  | .InconsistentTabs o => .InconsistentTabs o
  | .TooManyIndentLevels o => .TooManyIndentLevels o
  | .IndentTooWide o => .IndentTooWide o
  | .InconsistentDedent o => .InconsistentDedent o
  | .UnmatchedBracket o => .UnmatchedBracket o
  | .UnclosedBracket o => .UnclosedBracket o
  | .TooManyNestedBrackets o => .TooManyNestedBrackets o
  | .TooManyNestedStrings o => .TooManyNestedStrings o
  | .TooManyNestedFields o => .TooManyNestedFields o

def nameLen (s : List Nat) (b : Nat) : Nat := ((s.drop b).takeWhile encoding_name_character).length

def namePair (s : List Nat) (k : Nat) : Nat × Nat := (k, k + nameLen s k)

def pairVal (p : Usize × Usize) : Nat × Nat := (p.1.val, p.2.val)

theorem cf_of_err {T E : Type} (x : E)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T)
    (h : core.result.Result.Err x = unbranch cf) :
    cf = .Break (.Err x) := by
  rcases cf with v | (n | e)
  · simp [unbranch] at h
  · exact nomatch n
  · simp only [unbranch, core.result.Result.Err.injEq] at h
    rw [h]

theorem cf_of_ok {T E : Type} (v : T)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T)
    (h : core.result.Result.Ok v = unbranch cf) :
    cf = .Continue v := by
  rcases cf with w | (n | e)
  · simp only [unbranch, core.result.Result.Ok.injEq] at h
    rw [h]
  · exact nomatch n
  · simp [unbranch] at h

end Proofs.Lexical.Lines
