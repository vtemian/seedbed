import Spec.Grammar

namespace Spec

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
  | _ => none

def Rule.isStub (r : Rule) : Bool := r.written.isNone

def spine (stub : Rule → Peg Rule) (r : Rule) : Peg Rule :=
  match r.written with
  | some body => body
  | none => stub r

def noMatchBodies : Rule → Peg Rule := fun _ => Peg.never

theorem spine_body (r : Rule) : spine Rule.body r = r.body := by
  cases r <;> rfl

end Spec
