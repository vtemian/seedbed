import Spec.TypeScript.Grammar

namespace Spec.TypeScript.Initial.ArrowExample

private def arrow (comma : Bool) : Node → Bool
  | .mk span (.arrowFunction
      ⟨types, [.mk tp (.typeParameter (.mk tn .identifier))], trailing⟩
      ⟨params, [.mk p (.parameter (.mk x .identifier)
        (some (.mk t (.typeReference (.mk id .identifier) none))))], false⟩
      (.mk op .equalsGreaterThanToken) (.mk body .identifier)) =>
    let d := (!comma).toNat
    span == ⟨11, 26 - d⟩ && types == ⟨12, 14 - d⟩ && trailing == comma &&
      tp == ⟨12, 13⟩ && tn == tp && params == ⟨16 - d, 20 - d⟩ && p == params &&
      x == ⟨16 - d, 17 - d⟩ && t == ⟨19 - d, 20 - d⟩ && id == t &&
      op == ⟨22 - d, 24 - d⟩ && body == ⟨25 - d, 26 - d⟩
  | _ => false

private def tree (comma : Bool) : Node → Bool
  | .mk file (.sourceFile ⟨statements, [.mk stmt (.variableStatement
      (.mk list (.variableDeclarationList .kwConst ⟨decls,
        [.mk decl (.variableDeclaration (.mk name .identifier) none value)], false⟩)))], false⟩
      (.mk eof .endOfFileToken)) =>
    let n := 26 + comma.toNat
    file == ⟨0, n⟩ && statements == file && stmt == file && eof == ⟨n, n⟩ &&
      list == ⟨0, n - 1⟩ && decls == ⟨5, n - 1⟩ && decl == ⟨6, n - 1⟩ &&
      name == ⟨6, 8⟩ && arrow comma value
  | _ => false

private def token (kind : TokenKind) (start stop : Nat) (space := false) : Token :=
  let leading := if space then [⟨.space, ⟨start - 1, start⟩⟩] else []
  let goal := if kind == .less || kind == .greater then Goal.typeDelimiter else Goal.normal
  ⟨kind, ⟨start, stop⟩, leading, goal, .plain⟩

private def tokens (comma : Bool) : List Token :=
  let d := (!comma).toNat
  let after := fun k a b space => token k (a - d) (b - d) space
  [token .kwConst 0 5, token .identifier 6 8 true, token .equal 9 10 true,
    token .less 11 12 true, token .identifier 12 13] ++
  (if comma then [token .comma 13 14] else []) ++
  [after .greater 14 15 false, after .leftParen 15 16 false, after .identifier 16 17 false,
    after .colon 17 18 false, after .identifier 19 20 true, after .rightParen 20 21 false,
    after .arrow 22 24 true, after .identifier 25 26 true, after .semicolon 26 27 false,
    after .eof 27 27 false]

private def check (text : String) (mode : Mode) (comma : Bool) : Bool :=
  match parse (ascii text) mode 20 with
  | .hit value next trace =>
    next == 26 + comma.toNat && tree comma value && trace.tokens == tokens comma
  | .fail _ => false

example : check "const id = <T,>(x: T) => x;" .tsx true = true := by decide +kernel

example : check "const id = <T,>(x: T) => x;" .ts true = true := by decide +kernel

example : check "const id = <T>(x: T) => x;" .ts false = true := by decide +kernel

example : (match parse (ascii "const id = <T>(x: T) => x;") .tsx 20 with
    | .fail (.syntaxError 10) => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Initial.ArrowExample
