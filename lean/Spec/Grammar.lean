import Spec.Peg

namespace Spec

inductive Rule (X : Type) where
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
  | ext (x : X)
  deriving DecidableEq, Repr

namespace Body

open Peg

def word (s : String) : List Nat := s.toList.map Char.toNat

def rule {X : Type} (alts : List (List (Peg (Rule X)))) : Peg (Rule X) := .choice (alts.map .seq)

def file {X : Type} : Peg (Rule X) := rule [[opt (ref .statements), tok .EndOfFile]]

def statements {X : Type} : Peg (Rule X) := rule [[plus (ref .statement)]]

def statement {X : Type} : Peg (Rule X) := rule [[ref .compound_stmt], [ref .simple_stmts]]

def simple_stmts {X : Type} : Peg (Rule X) := rule
  [ [ref .simple_stmt, notAhead (tok .Semi), tok .Newline]
  , [gather (tok .Semi) (ref .simple_stmt), opt (tok .Semi), tok .Newline] ]

def simple_stmt {X : Type} : Peg (Rule X) := rule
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

def pass_stmt {X : Type} : Peg (Rule X) := rule [[tok .KwPass]]

def raise_stmt {X : Type} : Peg (Rule X) := rule
  [ [tok .KwRaise, ref .expression, opt (seq [tok .KwFrom, ref .expression])]
  , [tok .KwRaise] ]

def star_expressions {X : Type} : Peg (Rule X) := rule
  [ [ref .star_expression, plus (seq [tok .Comma, ref .star_expression]), opt (tok .Comma)]
  , [ref .star_expression, tok .Comma]
  , [ref .star_expression] ]

def star_expression {X : Type} : Peg (Rule X) := rule
  [ [tok .Star, ref .bitwise_or]
  , [ref .expression] ]

def expression {X : Type} : Peg (Rule X) := rule
  [ [ref .disjunction, tok .KwIf, ref .disjunction, tok .KwElse, ref .expression]
  , [ref .disjunction]
  , [ref .lambdef] ]

def named_expression {X : Type} : Peg (Rule X) := rule
  [ [ref .assignment_expression]
  , [ref .expression, notAhead (tok .ColonEqual)] ]

def assignment_expression {X : Type} : Peg (Rule X) := rule
  [[tok .Name, tok .ColonEqual, cut, ref .expression]]

def disjunction {X : Type} : Peg (Rule X) := rule
  [ [ref .conjunction, plus (seq [tok .KwOr, ref .conjunction])]
  , [ref .conjunction] ]

def conjunction {X : Type} : Peg (Rule X) := rule
  [ [ref .inversion, plus (seq [tok .KwAnd, ref .inversion])]
  , [ref .inversion] ]

def inversion {X : Type} : Peg (Rule X) := rule
  [ [tok .KwNot, ref .inversion]
  , [ref .comparison] ]

def comparison {X : Type} : Peg (Rule X) := rule
  [ [ref .bitwise_or, plus (ref .compare_op_bitwise_or_pair)]
  , [ref .bitwise_or] ]

def bitwise_or {X : Type} : Peg (Rule X) := rule
  [ [ref .bitwise_or, tok .Vbar, ref .bitwise_xor]
  , [ref .bitwise_xor] ]

def bitwise_xor {X : Type} : Peg (Rule X) := rule
  [ [ref .bitwise_xor, tok .Circumflex, ref .bitwise_and]
  , [ref .bitwise_and] ]

def bitwise_and {X : Type} : Peg (Rule X) := rule
  [ [ref .bitwise_and, tok .Amper, ref .shift_expr]
  , [ref .shift_expr] ]

def shift_expr {X : Type} : Peg (Rule X) := rule
  [ [ref .shift_expr, tok .LeftShift, ref .sum]
  , [ref .shift_expr, tok .RightShift, ref .sum]
  , [ref .sum] ]

def sum {X : Type} : Peg (Rule X) := rule
  [ [ref .sum, tok .Plus, ref .term]
  , [ref .sum, tok .Minus, ref .term]
  , [ref .term] ]

def term {X : Type} : Peg (Rule X) := rule
  [ [ref .term, tok .Star, ref .factor]
  , [ref .term, tok .Slash, ref .factor]
  , [ref .term, tok .DoubleSlash, ref .factor]
  , [ref .term, tok .Percent, ref .factor]
  , [ref .term, tok .At, ref .factor]
  , [ref .factor] ]

def factor {X : Type} : Peg (Rule X) := rule
  [ [tok .Plus, ref .factor]
  , [tok .Minus, ref .factor]
  , [tok .Tilde, ref .factor]
  , [ref .power] ]

def power {X : Type} : Peg (Rule X) := rule
  [ [ref .await_primary, tok .DoubleStar, ref .factor]
  , [ref .await_primary] ]

def await_primary {X : Type} : Peg (Rule X) := rule
  [ [tok .KwAwait, ref .primary]
  , [ref .primary] ]

def primary {X : Type} : Peg (Rule X) := rule
  [ [ref .primary, tok .Dot, tok .Name]
  , [ref .primary, ref .genexp]
  , [ref .primary, tok .Lpar, opt (ref .arguments), tok .Rpar]
  , [ref .primary, tok .Lsqb, ref .slices, tok .Rsqb]
  , [ref .atom] ]

def atom {X : Type} : Peg (Rule X) := rule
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

def group {X : Type} : Peg (Rule X) := rule
  [[tok .Lpar, choice [ref .yield_expr, ref .named_expression], tok .Rpar]]

end Body

def Rule.written {X : Type} : Rule X → Option (Peg (Rule X))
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
  | .ext _ => none

def Rule.isStub {X : Type} (r : Rule X) : Bool := r.written.isNone

def Rule.leftRecursive {X : Type} : Rule X → Bool
  | .bitwise_or => true
  | .bitwise_xor => true
  | .bitwise_and => true
  | .shift_expr => true
  | .sum => true
  | .term => true
  | .primary => true
  | _ => false

def Rule.memoised {X : Type} : Rule X → Bool
  | .simple_stmt => true
  | .star_expression => true
  | .expression => true
  | .disjunction => true
  | .conjunction => true
  | .inversion => true
  | .factor => true
  | .await_primary => true
  | _ => false

def spine {X : Type} (stub : Rule X → Peg (Rule X)) (r : Rule X) : Peg (Rule X) :=
  match r.written with
  | some body => body
  | none => stub r

def noMatchBodies {X : Type} : Rule X → Peg (Rule X) := fun _ => Peg.never

end Spec
