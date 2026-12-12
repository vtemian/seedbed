import Spec.Lexical.FStrings

namespace Spec.Lexical

open Re

def implicit_terminator (text : List Nat) : Bool := text.getLast?.any fun b => !line_end b

def comments : Re := seqs [lit "#", star (char fun b => !line_end b)]

def whitespace (b : Nat) : Bool := oneOf " \t" b || b == 0x0C

def explicit_joining : Re := seqs [lit "\\", newline]

def joined_at_end_of_input (s : List Nat) (stop : Nat) : Bool := s.length ≤ stop

def line_joining (s : List Nat) (i : Nat) : Except LexError Nat :=
  match explicit_joining.longest (s.drop i) with
  | some n => if joined_at_end_of_input s (i + n) then .error (.UnexpectedByte i) else .ok (i + n)
  | none => .error (.UnexpectedByte i)

def between_tokens (s : List Nat) : Nat → Nat → Except LexError Nat
  | 0, i => .ok i
  | fuel + 1, i =>
    match s.drop i with
    | b :: _ =>
      if whitespace b then between_tokens s fuel (i + 1)
      else if is '\\' b then (line_joining s i).bind (between_tokens s fuel)
      else .ok i
    | [] => .ok i

def blank_lines (s : List Nat) (i : Nat) : Bool :=
  match s.drop i with
  | b :: _ => line_end b || is '#' b
  | [] => true

def implicit_joining (st : Stack) : Bool := 0 < depth st

def logical_lines (st : Stack) (line_has_token : Bool) : TokenKind :=
  if !implicit_joining st && line_has_token then .Newline else .NonLogicalNewline

structure Column where
  tab_to_eight : Nat
  tab_as_one : Nat
  deriving DecidableEq

def Column.zero : Column := ⟨0, 0⟩

def tabsize : Nat := 8

def ALTTABSIZE : Nat := 1

def MAXINDENT : Nat := 100

def MAX_COLUMN : Nat := 2147483647

def too_wide (c : Column) : Bool := MAX_COLUMN < c.tab_to_eight || MAX_COLUMN < c.tab_as_one

def next_column (c : Column) (b : Nat) : Column :=
  if b == 0x0C then Column.zero
  else if is '\t' b then
    ⟨(c.tab_to_eight / tabsize + 1) * tabsize, (c.tab_as_one / ALTTABSIZE + 1) * ALTTABSIZE⟩
  else ⟨c.tab_to_eight + 1, c.tab_as_one + 1⟩

structure Leading where
  stop : Nat
  line : Nat
  column : Column
  cont_line_col : Nat

def leading_whitespace (s : List Nat) : Nat → Leading → Except LexError Leading
  | 0, l => .ok l
  | fuel + 1, l =>
    match s.drop l.stop with
    | b :: _ =>
      if whitespace b then
        if too_wide l.column then .error (.IndentTooWide l.stop)
        else leading_whitespace s fuel { l with stop := l.stop + 1, column := next_column l.column b }
      else if is '\\' b then
        (line_joining s l.stop).bind fun e =>
          leading_whitespace s fuel
            { l with stop := e, line := e,
                     cont_line_col := if l.cont_line_col == 0 then l.column.tab_to_eight
                                      else l.cont_line_col }
      else .ok l
    | [] => .ok l

def indentation_level (l : Leading) : Column :=
  if l.cont_line_col == 0 then l.column else ⟨l.cont_line_col, l.cont_line_col⟩

def larger (than c : Column) : Bool := than.tab_to_eight < c.tab_to_eight

def dedent (indents : List Column) (column : Column) (i : Nat) :
    Except LexError (List Tok × List Column) :=
  match indents.dropWhile (larger column) with
  | top :: rest =>
    if top.tab_to_eight != column.tab_to_eight then .error (.InconsistentDedent i)
    else if top.tab_as_one != column.tab_as_one then .error (.InconsistentTabs i)
    else .ok ((indents.takeWhile (larger column)).map fun _ => ⟨.Dedent, i, i⟩, top :: rest)
  | [] => .error (.InconsistentDedent i)

def indentation (indents : List Column) (l : Leading) : Except LexError (List Tok × List Column) :=
  let column := indentation_level l
  match indents with
  | top :: _ =>
    if larger top column then
      if MAXINDENT ≤ indents.length then .error (.TooManyIndentLevels l.stop)
      else if column.tab_as_one ≤ top.tab_as_one then .error (.InconsistentTabs l.stop)
      else .ok ([⟨.Indent, l.line, l.stop⟩], column :: indents)
    else dedent indents column l.stop
  | [] => .error (.InconsistentDedent l.stop)

def dedents_at_end (indents : List Column) (n : Nat) : List Tok :=
  (indents.filter fun c => 0 < c.tab_to_eight).map fun _ => ⟨.Dedent, n, n⟩

end Spec.Lexical
