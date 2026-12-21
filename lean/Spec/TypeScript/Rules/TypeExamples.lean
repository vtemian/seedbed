import Spec.TypeScript.Eval
import Spec.TypeScript.Rules.Types

namespace Spec.TypeScript.Initial.TypeExamples

private def parse (r : Rule) (text : String) (depth : Nat := 5) : Reply (Value r) :=
  run typeGrammar (ascii text) depth r (.root .tsx) 0

private def failure {α : Type} : Reply α → Option Failure
  | .fail reason => some reason
  | .hit _ _ _ => none

private def nested : Node → Bool
  | .mk outer (.typeReference (.mk a .identifier) (some ⟨args,
      [.mk inner (.typeReference (.mk b .identifier) (some ⟨args', [.mk n .numberKeyword], false⟩))],
      false⟩)) =>
    outer == ⟨0, 16⟩ && a == ⟨0, 3⟩ && args == ⟨4, 15⟩ && inner == ⟨4, 15⟩ &&
      b == ⟨4, 7⟩ && args' == ⟨8, 14⟩ && n == ⟨8, 14⟩
  | _ => false

example : (match parse .type "Box<Box<number>>" with
    | .hit tree 16 _ => nested tree
    | _ => false) = true := by decide +kernel

private def traceOf {α : Type} : Reply α → List (TokenKind × Goal × Span)
  | .hit _ _ trace => trace.tokens.map fun t => (t.kind, t.goal, t.span)
  | .fail _ => []

example : traceOf (parse .type "Box<Box<number>>") =
    [(.identifier, .normal, ⟨0, 3⟩), (.less, .typeDelimiter, ⟨3, 4⟩),
     (.identifier, .normal, ⟨4, 7⟩), (.less, .typeDelimiter, ⟨7, 8⟩),
     (.kwNumber, .normal, ⟨8, 14⟩), (.greater, .typeDelimiter, ⟨14, 15⟩),
     (.greater, .typeDelimiter, ⟨15, 16⟩)] := by decide +kernel

example : failure (parse .type "Box<Box<number>>" 4) = some .exhausted := by decide +kernel

example : failure (parse .type_arguments "<T") = some .miss := by decide +kernel

example : traceOf (parse .type "Box<T") = [(.identifier, .normal, ⟨0, 3⟩)] := by decide +kernel

example : (match parse .type_arguments " < A , B >" with
    | .hit ⟨span, ⟨items, [a, b], false⟩⟩ 10 _ =>
      span == ⟨1, 10⟩ && items == ⟨2, 8⟩ && a.span == ⟨3, 4⟩ && b.span == ⟨7, 8⟩
    | _ => false) = true := by decide +kernel

example : failure (parse .type_arguments "<A,,B>") = some .miss := by decide +kernel
example : failure (parse .type_arguments "<A,B<C>") = some .miss := by decide +kernel
example : failure (parse .type_arguments "<if<T>>") = some .miss := by decide +kernel
example : failure (parse .type_arguments "<T, class>") = some .miss := by decide +kernel
example : failure (parse .type_arguments "<T, \\u0069f>") = some .miss := by decide +kernel

example : traceOf (parse .type_arguments "<type,as>") =
    [(.less, .typeDelimiter, ⟨0, 1⟩), (.kwType, .normal, ⟨1, 5⟩),
     (.comma, .normal, ⟨5, 6⟩), (.kwAs, .normal, ⟨6, 8⟩),
     (.greater, .typeDelimiter, ⟨8, 9⟩)] := by decide +kernel

example : (match parse .type "Pair<A,,B>" with
    | reply@(.hit (.mk span (.typeReference id none)) 4 _) =>
      span == id.span && traceOf reply == [(.identifier, .normal, ⟨0, 4⟩)]
    | _ => false) = true := by decide +kernel

example : failure (parse .type_arguments "<A,B<C>>" 3) = some .exhausted := by decide +kernel
example : failure (parse .type_arguments "<A,B<C>>" 4) = none := by decide +kernel

example : failure (parse .type_arguments "<A, \x00>") =
    some (.lexical ⟨.unexpectedByte, 4⟩) := by decide +kernel

example : failure (parse .type "Pair<A, /*") =
    some (.lexical ⟨.unterminatedComment, 10⟩) := by decide +kernel

private def typeParameters (text : String) : Option (Span × Span × Bool) :=
  match parse .type_parameters text with
  | .hit ⟨span, ⟨items, [.mk _ (.typeParameter (.mk _ .identifier))], trailing⟩⟩ _ _ =>
    some (span, items, trailing)
  | _ => none

example : typeParameters "<T,>" = some (⟨0, 4⟩, ⟨1, 3⟩, true) := by decide +kernel

example : typeParameters "<T>" = some (⟨0, 3⟩, ⟨1, 2⟩, false) := by decide +kernel

example : (match parse .parameter_list "( x : T )" with
    | .hit ⟨span, ⟨items, [.mk p (.parameter name (some (.mk t (.typeReference id none))))],
        false⟩⟩ 9 _ =>
      span == ⟨0, 9⟩ && items == ⟨1, 7⟩ && p == ⟨2, 7⟩ && name.span == ⟨2, 3⟩ &&
        t == ⟨6, 7⟩ && id.span == t
    | _ => false) = true := by decide +kernel

example : (match parse .parameter_list "(x)" with
    | .hit ⟨_, ⟨_, [.mk p (.parameter name none)], false⟩⟩ 3 _ => p == ⟨1, 2⟩ && p == name.span
    | _ => false) = true := by decide +kernel

example : failure (parse .type_parameters "<T extends A>") = some .miss := by decide +kernel

example : failure (parse .type_assertion "<T>x") = some (.pending .type_assertion) := by decide +kernel

private def typeEnd (s : String) : Option Nat :=
  match run typeGrammar (ascii s) 6 .type (.root .ts) 0 with
  | .hit _ pos _ => some pos
  | .fail _ => none

example : typeEnd "A/*x*/<B>=x" = some 9 := by decide +kernel
example : typeEnd "A/*\n*/<B>=x" = some 1 := by decide +kernel
example : typeEnd "A\n<B>=x" = some 1 := by decide +kernel
example : typeEnd "A<\nB\n>=x" = some 6 := by decide +kernel
example : typeEnd "number<B>" = some 6 := by decide +kernel
example : typeEnd "if<T>" = some 5 := by decide +kernel

example : (match run typeGrammar (ascii "(number: number)") 4 .parameter_list (.root .ts) 0 with
    | .hit ⟨_, ⟨_, [.mk _ (.parameter (.mk _ .identifier) (some (.mk _ .numberKeyword)))], _⟩⟩ _ _ =>
      true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Initial.TypeExamples
