import Spec.TypeScript.Grammar
import Spec.TypeScript.KeywordEscape

namespace Spec.TypeScript.Initial.KeywordEscapeExamples

private def checks (text : String) (expected : Option Nat) (mode : Mode := .ts) : Bool :=
  let src := ascii text
  match runFile grammar src (.root mode) 32 with
  | .fail _ => false
  | .hit (statements, eof) next _ =>
    let file := Node.mk ⟨0, next⟩ (.sourceFile statements (.mk eof.span .endOfFileToken))
    firstKeywordEscape src file == expected

example : checks "i\\u0066 (x) y;" (some 0) = true := by decide +kernel
example : checks "  c\\u{6f}nst x = y;" (some 2) = true := by decide +kernel
example : checks "<T,>(x: T) => f<n\\u0075mber>(x);" (some 16) .tsx = true := by decide +kernel
example : checks "obj.\\u0069f;" none = true := by decide +kernel
example : checks "const n\\u0075mber = \\u{6e}umber;" none = true := by decide +kernel
example : checks "const x: \\u0069f<T> = y;" none = true := by decide +kernel
example : checks "const /*\\u0069f*/ x: number = obj.\\u0069f;" none = true := by decide +kernel
example : checks "<T,>(x: numbe\\u{72}) => x;" (some 8) .tsx = true := by decide +kernel
example : checks "f<n\\u0075mber>(x); \\u0069f (x) y;" (some 2) = true := by decide +kernel

end Spec.TypeScript.Initial.KeywordEscapeExamples
