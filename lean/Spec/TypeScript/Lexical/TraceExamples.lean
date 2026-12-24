import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial

private def tokens (text : String) (goals : List Goal) (mode : Mode := .ts) : Option (List (TokenKind × Nat × Nat)) :=
  (replay (ascii text) 0 goals mode).map fun ts => ts.map fun t => (t.kind, t.span.start, t.span.stop)

private def arrowGoals : List Goal :=
  [.normal, .normal, .normal, .typeDelimiter, .normal, .normal, .typeDelimiter,
   .normal, .normal, .normal, .normal, .normal, .normal, .normal, .normal, .normal]

example : tokens "const id = <T,>(x: T) => x;" arrowGoals .tsx =
    some [(.kwConst, 0, 5), (.identifier, 6, 8), (.equal, 9, 10), (.less, 11, 12),
      (.identifier, 12, 13), (.comma, 13, 14), (.greater, 14, 15), (.leftParen, 15, 16),
      (.identifier, 16, 17), (.colon, 17, 18), (.identifier, 19, 20), (.rightParen, 20, 21),
      (.arrow, 22, 24), (.identifier, 25, 26), (.semicolon, 26, 27), (.eof, 27, 27)] := by
  with_unfolding_all rfl

example : tokens "if (ok) /x/g.test(s);"
    [.normal, .normal, .normal, .normal, .regex, .normal, .normal, .normal, .normal,
      .normal, .normal, .normal] =
    some [(.kwIf, 0, 2), (.leftParen, 3, 4), (.identifier, 4, 6), (.rightParen, 6, 7),
      (.regex, 8, 12), (.dot, 12, 13), (.identifier, 13, 17), (.leftParen, 17, 18),
      (.identifier, 18, 19), (.rightParen, 19, 20), (.semicolon, 20, 21), (.eof, 21, 21)] := by
  with_unfolding_all rfl

example : tokens "/x/g" [.normal, .normal] = none := by with_unfolding_all rfl
example : tokens "/x/g" [.regex, .normal] =
    some [(.regex, 0, 4), (.eof, 4, 4)] := by with_unfolding_all rfl

example : tokens "await /import.meta/ + x;" (List.replicate 10 .normal) =
    some [(.kwAwait, 0, 5), (.slash, 6, 7), (.kwImport, 7, 13), (.dot, 13, 14),
      (.identifier, 14, 18), (.slash, 18, 19), (.plus, 20, 21), (.identifier, 22, 23),
      (.semicolon, 23, 24), (.eof, 24, 24)] := by with_unfolding_all rfl

example : tokens "await /import.meta/ + x;" [.normal, .regex, .normal, .normal, .normal, .normal] =
    some [(.kwAwait, 0, 5), (.regex, 6, 19), (.plus, 20, 21), (.identifier, 22, 23),
      (.semicolon, 23, 24), (.eof, 24, 24)] := by with_unfolding_all rfl

example : tokens ">>" [.typeDelimiter, .typeDelimiter, .normal] =
    some [(.greater, 0, 1), (.greater, 1, 2), (.eof, 2, 2)] := by with_unfolding_all rfl

example : tokens ">>" [.normal, .normal] =
    some [(.rightShift, 0, 2), (.eof, 2, 2)] := by with_unfolding_all rfl

example : tokens "<a-b/>" [.normal, .jsxTag, .jsxTag, .jsxTag, .normal] .tsx =
    some [(.less, 0, 1), (.identifier, 1, 4), (.slash, 4, 5), (.greater, 5, 6),
      (.eof, 6, 6)] := by with_unfolding_all rfl

example : tokens "/*x*/" [.normal] = some [(.eof, 5, 5)] := by with_unfolding_all rfl
example : tokens "/*x" [.normal] = none := by with_unfolding_all rfl
example : tokens "" [] = none := by rfl
example : tokens "" [.normal, .normal] = none := by with_unfolding_all rfl

example : tokens "x</A>" (List.replicate 6 .normal) .ts =
    some [(.identifier, 0, 1), (.less, 1, 2), (.slash, 2, 3), (.identifier, 3, 4),
      (.greater, 4, 5), (.eof, 5, 5)] := by decide +kernel

example : tokens "x</A>" (List.replicate 5 .normal) .tsx =
    some [(.identifier, 0, 1), (.lessSlash, 1, 3), (.identifier, 3, 4),
      (.greater, 4, 5), (.eof, 5, 5)] := by decide +kernel

example : tokens "x</A>" (List.replicate 6 .normal) .tsx = none := by decide +kernel
example : tokens "x</A>" (List.replicate 5 .normal) .ts = none := by decide +kernel

end Spec.TypeScript.Initial
