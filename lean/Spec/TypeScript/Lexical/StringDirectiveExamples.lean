import Spec.TypeScript.Lexical.StringLiteral

namespace Spec.TypeScript

private def ascii (s : String) : Source := s.toList.map Char.toNat

private def checkAt (leading : Source) (spelling value : String) (plain : Bool) : Bool :=
  let src := leading ++ ascii spelling ++ [59]
  match stringLiteral src leading.length with
  | .ok (some literal) =>
    let raw := literal.span.bytes src
    let exactSpelling := raw == ascii "\"use strict\"" || raw == ascii "'use strict'"
    raw == ascii spelling && literal.value == ascii value && exactSpelling == plain
  | _ => false

private def checkSpelling (spelling : String) (plain : Bool) (value := "use strict") : Bool :=
  checkAt [] spelling value plain && checkAt (ascii "/*a*/ ") spelling value plain

example : checkSpelling "\"use strict\"" true = true := by cbv
example : checkSpelling "'use strict'" true = true := by cbv
example : checkSpelling "\"use \\x73trict\"" false = true := by cbv
example : checkSpelling "'use \\u0073trict'" false = true := by cbv
example : checkSpelling "\"use \\u{73}trict\"" false = true := by cbv
example : checkSpelling "'use \\\r\nstrict'" false = true := by cbv
example : checkSpelling "'use strict '" false "use strict " = true := by cbv

end Spec.TypeScript
