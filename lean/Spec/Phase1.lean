import Spec.Grammar

namespace Spec.Phase1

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

theorem phase1_agrees :
    file = Body.file ∧
    statements = Body.statements ∧
    statement = Body.statement ∧
    simple_stmts = Body.simple_stmts ∧
    simple_stmt = Body.simple_stmt ∧
    pass_stmt = Body.pass_stmt ∧
    raise_stmt = Body.raise_stmt ∧
    star_expressions = Body.star_expressions ∧
    star_expression = Body.star_expression ∧
    expression = Body.expression ∧
    named_expression = Body.named_expression ∧
    assignment_expression = Body.assignment_expression ∧
    disjunction = Body.disjunction ∧
    conjunction = Body.conjunction ∧
    inversion = Body.inversion ∧
    comparison = Body.comparison ∧
    bitwise_or = Body.bitwise_or ∧
    bitwise_xor = Body.bitwise_xor ∧
    bitwise_and = Body.bitwise_and ∧
    shift_expr = Body.shift_expr ∧
    sum = Body.sum ∧
    term = Body.term ∧
    factor = Body.factor ∧
    power = Body.power ∧
    await_primary = Body.await_primary ∧
    primary = Body.primary ∧
    atom = Body.atom ∧
    group = Body.group :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Spec.Phase1
