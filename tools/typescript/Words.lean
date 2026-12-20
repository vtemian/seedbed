import Lean.Data.Json
import Spec.TypeScript.Lexical.KeywordToken
import Spec.TypeScript.Lexical.WordKey

open Lean Spec.TypeScript

def categoryName : WordClass → String
  | .reserved => "reserved"
  | .futureReserved => "futureReserved"
  | .contextual => "contextual"

def checkSpelling (word : Word) (text : String) (fixed braced : Bool) : IO Unit := do
  let src := Spec.Lexical.utf8_text ("." ++ text ++ ";")
  let (read, other) := if word.category == .contextual then (contextualWord, keyword)
    else (keyword, contextualWord)
  let .ok (some hit) := read src 1 | throw (IO.userError s!"Missed word {text}")
  let .ok none := other src 1 | throw (IO.userError s!"Ambiguous word {text}")
  let id := hit.identifier
  unless hit.word == word && id.value == word.codes && id.fixed == fixed && id.braced == braced &&
      id.span == ⟨1, text.length + 1⟩ do
    throw (IO.userError s!"Wrong word or flags for {text}")

def main : IO Unit := do
  for word in wordTable do
    let c :: rest := word.text.toList | throw (IO.userError "Empty word")
    let hex := String.ofList (Nat.toDigits 16 c.toNat)
    checkSpelling word word.text false false
    checkSpelling word ("\\u00" ++ hex ++ String.ofList rest) true false
    checkSpelling word ("\\u{" ++ hex ++ "}" ++ String.ofList rest) false true
  let rows := wordTable.map fun word =>
    Json.mkObj [("text", toJson word.text), ("category", toJson (categoryName word.category)),
      ("kind", toJson word.kind.name), ("key", toJson (toString (wordKey word.codes)))]
  IO.println (toJson rows).compress
