import Spec.Peg

namespace Spec

inductive Rule where
  | file
  | statements
  | statement
  | simple_stmts
  | simple_stmt
  | pass_stmt
  | raise_stmt
  | star_expressions
  | star_expression
  | expression
  | named_expression
  | assignment_expression
  | disjunction
  | conjunction
  | inversion
  | comparison
  | bitwise_or
  | bitwise_xor
  | bitwise_and
  | shift_expr
  | sum
  | term
  | factor
  | power
  | await_primary
  | primary
  | atom
  | group
  | compound_stmt
  | assignment
  | type_alias
  | return_stmt
  | import_stmt
  | del_stmt
  | yield_stmt
  | assert_stmt
  | break_stmt
  | continue_stmt
  | global_stmt
  | nonlocal_stmt
  | lambdef
  | compare_op_bitwise_or_pair
  | strings
  | tuple
  | genexp
  | list
  | listcomp
  | dict
  | set
  | dictcomp
  | setcomp
  | arguments
  | slices
  | yield_expr
  deriving DecidableEq, Repr

namespace Body

open Peg

def word (s : String) : List Nat := s.toList.map Char.toNat

def rule (alts : List (List (Peg Rule))) : Peg Rule := .choice (alts.map .seq)

def file : Peg Rule := rule [[opt (ref .statements), tok .EndOfFile]]

def statements : Peg Rule := rule [[plus (ref .statement)]]

def statement : Peg Rule := rule [[ref .compound_stmt], [ref .simple_stmts]]

def simple_stmts : Peg Rule := rule
  [ [ref .simple_stmt, notAhead (tok .Semi), tok .Newline]
  , [gather (tok .Semi) (ref .simple_stmt), opt (tok .Semi), tok .Newline] ]

def simple_stmt : Peg Rule := rule
  [ [ref .assignment]
  , [ahead (soft (word "type")), ref .type_alias]
  , [ref .star_expressions]
  , [ahead (tok .KwReturn), ref .return_stmt]
  , [ahead (choice [tok .KwImport, tok .KwFrom]), ref .import_stmt]
  , [ahead (tok .KwRaise), ref .raise_stmt]
  , [ahead (tok .KwPass), ref .pass_stmt]
  , [ahead (tok .KwDel), ref .del_stmt]
  , [ahead (tok .KwYield), ref .yield_stmt]
  , [ahead (tok .KwAssert), ref .assert_stmt]
  , [ahead (tok .KwBreak), ref .break_stmt]
  , [ahead (tok .KwContinue), ref .continue_stmt]
  , [ahead (tok .KwGlobal), ref .global_stmt]
  , [ahead (tok .KwNonlocal), ref .nonlocal_stmt] ]

def pass_stmt : Peg Rule := rule [[tok .KwPass]]

def raise_stmt : Peg Rule := rule
  [ [tok .KwRaise, ref .expression, opt (seq [tok .KwFrom, ref .expression])]
  , [tok .KwRaise] ]

def star_expressions : Peg Rule := rule
  [ [ref .star_expression, plus (seq [tok .Comma, ref .star_expression]), opt (tok .Comma)]
  , [ref .star_expression, tok .Comma]
  , [ref .star_expression] ]

def star_expression : Peg Rule := rule
  [ [tok .Star, ref .bitwise_or]
  , [ref .expression] ]

def expression : Peg Rule := rule
  [ [ref .disjunction, tok .KwIf, ref .disjunction, tok .KwElse, ref .expression]
  , [ref .disjunction]
  , [ref .lambdef] ]

def named_expression : Peg Rule := rule
  [ [ref .assignment_expression]
  , [ref .expression, notAhead (tok .ColonEqual)] ]

def assignment_expression : Peg Rule := rule
  [[tok .Name, tok .ColonEqual, cut, ref .expression]]

def disjunction : Peg Rule := rule
  [ [ref .conjunction, plus (seq [tok .KwOr, ref .conjunction])]
  , [ref .conjunction] ]

def conjunction : Peg Rule := rule
  [ [ref .inversion, plus (seq [tok .KwAnd, ref .inversion])]
  , [ref .inversion] ]

def inversion : Peg Rule := rule
  [ [tok .KwNot, ref .inversion]
  , [ref .comparison] ]

def comparison : Peg Rule := rule
  [ [ref .bitwise_or, plus (ref .compare_op_bitwise_or_pair)]
  , [ref .bitwise_or] ]

def bitwise_or : Peg Rule := rule
  [ [ref .bitwise_or, tok .Vbar, ref .bitwise_xor]
  , [ref .bitwise_xor] ]

def bitwise_xor : Peg Rule := rule
  [ [ref .bitwise_xor, tok .Circumflex, ref .bitwise_and]
  , [ref .bitwise_and] ]

def bitwise_and : Peg Rule := rule
  [ [ref .bitwise_and, tok .Amper, ref .shift_expr]
  , [ref .shift_expr] ]

def shift_expr : Peg Rule := rule
  [ [ref .shift_expr, tok .LeftShift, ref .sum]
  , [ref .shift_expr, tok .RightShift, ref .sum]
  , [ref .sum] ]

def sum : Peg Rule := rule
  [ [ref .sum, tok .Plus, ref .term]
  , [ref .sum, tok .Minus, ref .term]
  , [ref .term] ]

def term : Peg Rule := rule
  [ [ref .term, tok .Star, ref .factor]
  , [ref .term, tok .Slash, ref .factor]
  , [ref .term, tok .DoubleSlash, ref .factor]
  , [ref .term, tok .Percent, ref .factor]
  , [ref .term, tok .At, ref .factor]
  , [ref .factor] ]

def factor : Peg Rule := rule
  [ [tok .Plus, ref .factor]
  , [tok .Minus, ref .factor]
  , [tok .Tilde, ref .factor]
  , [ref .power] ]

def power : Peg Rule := rule
  [ [ref .await_primary, tok .DoubleStar, ref .factor]
  , [ref .await_primary] ]

def await_primary : Peg Rule := rule
  [ [tok .KwAwait, ref .primary]
  , [ref .primary] ]

def primary : Peg Rule := rule
  [ [ref .primary, tok .Dot, tok .Name]
  , [ref .primary, ref .genexp]
  , [ref .primary, tok .Lpar, opt (ref .arguments), tok .Rpar]
  , [ref .primary, tok .Lsqb, ref .slices, tok .Rsqb]
  , [ref .atom] ]

def atom : Peg Rule := rule
  [ [tok .Name]
  , [tok .KwTrue]
  , [tok .KwFalse]
  , [tok .KwNone]
  , [ahead (choice [tok .String, tok .FstringStart, tok .TstringStart]), ref .strings]
  , [tok .Number]
  , [ahead (tok .Lpar), choice [ref .tuple, ref .group, ref .genexp]]
  , [ahead (tok .Lsqb), choice [ref .list, ref .listcomp]]
  , [ahead (tok .Lbrace), choice [ref .dict, ref .set, ref .dictcomp, ref .setcomp]]
  , [tok .Ellipsis] ]

def group : Peg Rule := rule
  [[tok .Lpar, choice [ref .yield_expr, ref .named_expression], tok .Rpar]]

end Body

def Rule.written : Rule → Option (Peg Rule)
  | .file => some Body.file
  | .statements => some Body.statements
  | .statement => some Body.statement
  | .simple_stmts => some Body.simple_stmts
  | .simple_stmt => some Body.simple_stmt
  | .pass_stmt => some Body.pass_stmt
  | .raise_stmt => some Body.raise_stmt
  | .star_expressions => some Body.star_expressions
  | .star_expression => some Body.star_expression
  | .expression => some Body.expression
  | .named_expression => some Body.named_expression
  | .assignment_expression => some Body.assignment_expression
  | .disjunction => some Body.disjunction
  | .conjunction => some Body.conjunction
  | .inversion => some Body.inversion
  | .comparison => some Body.comparison
  | .bitwise_or => some Body.bitwise_or
  | .bitwise_xor => some Body.bitwise_xor
  | .bitwise_and => some Body.bitwise_and
  | .shift_expr => some Body.shift_expr
  | .sum => some Body.sum
  | .term => some Body.term
  | .factor => some Body.factor
  | .power => some Body.power
  | .await_primary => some Body.await_primary
  | .primary => some Body.primary
  | .atom => some Body.atom
  | .group => some Body.group
  | .compound_stmt => none
  | .assignment => none
  | .type_alias => none
  | .return_stmt => none
  | .import_stmt => none
  | .del_stmt => none
  | .yield_stmt => none
  | .assert_stmt => none
  | .break_stmt => none
  | .continue_stmt => none
  | .global_stmt => none
  | .nonlocal_stmt => none
  | .lambdef => none
  | .compare_op_bitwise_or_pair => none
  | .strings => none
  | .tuple => none
  | .genexp => none
  | .list => none
  | .listcomp => none
  | .dict => none
  | .set => none
  | .dictcomp => none
  | .setcomp => none
  | .arguments => none
  | .slices => none
  | .yield_expr => none

def Rule.isStub (r : Rule) : Bool := r.written.isNone

def Rule.leftRecursive : Rule → Bool
  | .bitwise_or => true
  | .bitwise_xor => true
  | .bitwise_and => true
  | .shift_expr => true
  | .sum => true
  | .term => true
  | .primary => true
  | _ => false

def Rule.memoised : Rule → Bool
  | .simple_stmt => true
  | .star_expression => true
  | .expression => true
  | .disjunction => true
  | .conjunction => true
  | .inversion => true
  | .factor => true
  | .await_primary => true
  | _ => false

def spine (stub : Rule → Peg Rule) (r : Rule) : Peg Rule :=
  match r.written with
  | some body => body
  | none => stub r

def noMatchBodies : Rule → Peg Rule := fun _ => Peg.never

end Spec
