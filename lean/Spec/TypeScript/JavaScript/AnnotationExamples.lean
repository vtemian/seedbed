import Spec.TypeScript.JavaScript.Grammar

namespace Spec.TypeScript.JavaScript.Annotation

def binding : Source := Spec.Lexical.utf8_text "const 𐐀: T = 1"

private def issue {α : Type} : Initial.Reply α → Option Initial.Failure
  | .fail why => some why
  | .hit .. => none

private theorem issue_eq {α : Type} {a : Initial.Reply α} {why : Initial.Failure} :
    issue a = some why → a = .fail why := by
  cases a <;> simp [issue]

theorem binding_error (goal : SourceType) (mode : Mode) :
    Initial.run (grammar (.javascript goal)) binding 128 .file (.root mode) 0 =
      .fail (.syntaxError 11) := by
  change Initial.run (grammar (.javascript .script)) binding 128 .file (.root mode) 0 =
    .fail (.syntaxError 11)
  apply issue_eq
  cases mode <;> decide +kernel

private inductive Outcome where
  | error (why : Initial.Failure)
  | ok (info : Nat × List Nat)
  deriving DecidableEq

private def result (lang : Language) (mode : Mode) (src : Source) : Outcome :=
  match Initial.runFile (grammar lang) src (.root mode) 128 with
  | .fail why => .error why
  | .hit (items, _) stop _ =>
    let nodes := items.values.flatMap Full.Node.preorder
    .ok (stop, (nodes.filter (·.kind == .arrowFunction)).map (·.span.start))

private def js (text : String) := result (.javascript .script) .ts (Initial.ascii text)

example : result .typescript .ts binding = .ok (17, []) := by decide +kernel
example : result .typescript .tsx binding = .ok (17, []) := by decide +kernel
example : js "function f(x: T){}" = .error (.syntaxError 13) := by decide +kernel
example : js "function f(): T{}" = .error (.syntaxError 13) := by decide +kernel
example : js "function f(this: T){}" = .error (.syntaxError 16) := by decide +kernel
example : js "(x: T)=>x" = .error (.syntaxError 3) := by decide +kernel
example : js "(): T => 0" = .error (.syntaxError 3) := by decide +kernel
example : js "class C {x:T}" = .error (.syntaxError 11) := by decide +kernel
example : js "try{}catch(e:T){}" = .error (.syntaxError 13) := by decide +kernel
example : js "x as T" = .error (.syntaxError 4) := by decide +kernel
example : js "x satisfies T" = .error (.syntaxError 11) := by decide +kernel
example : js "type X = T" = .error (.syntaxError 8) := by decide +kernel
example : js "x: y" = .ok (4, []) := by decide +kernel
example : js "const {x:y}=o" = .ok (13, []) := by decide +kernel
example : js "({x:y})" = .ok (7, []) := by decide +kernel
example : js "a ? b ? (x) : y => z : c" = .ok (24, [14]) := by decide +kernel
example : result (.javascript .module) .tsx (Initial.ascii "<A x={c ? (x) : y=>y}/>") =
    .ok (23, [16]) := by decide +kernel
example : result .typescript .tsx (Initial.ascii "c ? (x): T => x : y") =
    .ok (19, [4]) := by decide +kernel

end Spec.TypeScript.JavaScript.Annotation
