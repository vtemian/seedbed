import Spec.TypeScript.Lexical.IdentifierName

namespace Spec.TypeScript

inductive WordClass where
  | reserved | futureReserved | contextual
  deriving DecidableEq, Repr

structure Word where
  text : String
  category : WordClass
  deriving DecidableEq, Repr

def Word.codes (word : Word) : List Nat := word.text.toList.map Char.toNat

def reservedWords : List String :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete",
   "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if",
   "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw",
   "true", "try", "typeof", "var", "void", "while", "with"]

def futureReservedWords : List String :=
  ["implements", "interface", "let", "package", "private", "protected", "public", "static", "yield"]

def contextualWords : List String :=
  ["abstract", "accessor", "as", "asserts", "assert", "any", "async", "await", "boolean",
   "constructor", "declare", "get", "infer", "intrinsic", "is", "keyof", "module", "namespace",
   "never", "out", "readonly", "require", "number", "object", "satisfies", "set", "string",
   "symbol", "type", "undefined", "unique", "unknown", "using", "from", "global", "bigint",
   "override", "of", "defer"]

def wordTable : List Word :=
  reservedWords.map (⟨·, .reserved⟩) ++ futureReservedWords.map (⟨·, .futureReserved⟩) ++
    contextualWords.map (⟨·, .contextual⟩)

def lookupWord (value : List Nat) : Option Word :=
  wordTable.find? fun word => word.codes == value

structure WordHit where
  identifier : IdentifierName
  word : Word
  deriving DecidableEq, Repr

abbrev WordResult := Except Diagnostic (Option WordHit)

def readWord (src : Source) (pos : Nat) (contextual : Bool) : WordResult :=
  match identifierName src pos with
  | .error d => .error d
  | .ok none => .ok none
  | .ok (some id) =>
    match lookupWord id.value with
    | none => .ok none
    | some word =>
      if (word.category == .contextual) = contextual then .ok (some ⟨id, word⟩)
      else .ok none

def keyword (src : Source) (pos : Nat) := readWord src pos false

def contextualWord (src : Source) (pos : Nat) := readWord src pos true

theorem wordTable_valid :
    wordTable.length = 84 ∧ (wordTable.map Word.codes).Nodup ∧
    wordTable.all (fun w => 2 ≤ w.codes.length && w.codes.length ≤ 11 &&
      w.codes.all (fun c => 97 ≤ c && c ≤ 122)) = true := by decide +kernel

theorem lookupWord_iff {value : List Nat} {word : Word} :
    lookupWord value = some word ↔ word ∈ wordTable ∧ word.codes = value := by
  constructor
  · intro h
    unfold lookupWord at h
    have he := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp he⟩
  · rintro ⟨hm, rfl⟩
    have h : wordTable.all (fun w => lookupWord w.codes == some w) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h word hm)

private def wordCase (read : Source → Nat → WordResult) (text : String) (word : Word)
    (fixed braced : Bool) : Bool :=
  match read (Lexical.utf8_text text) 0 with
  | .ok (some hit) => hit.word == word && hit.identifier.value == word.codes &&
      hit.identifier.fixed == fixed && hit.identifier.braced == braced
  | _ => false

example : wordCase keyword "if(" ⟨"if", .reserved⟩ false false := by decide +kernel
example : wordCase keyword "\\u0069f" ⟨"if", .reserved⟩ true false := by decide +kernel
example : wordCase keyword "y\\u{69}eld" ⟨"yield", .futureReserved⟩ false true := by decide +kernel
example : wordCase contextualWord "a\\u0073" ⟨"as", .contextual⟩ true false := by decide +kernel
example : wordCase contextualWord "\\u0061\\u{73}" ⟨"as", .contextual⟩ true true := by decide +kernel

example : ["ifx", "if0", "if𐐀", "If", "#if", "\\u0069z\\u{66}", "inte\\u0072faceX"].all
    (fun s => (keyword (Lexical.utf8_text s) 0).toOption == some none) = true := by decide +kernel
example : keyword (Lexical.utf8_text "as") 0 = .ok none := by with_unfolding_all rfl
example : contextualWord (Lexical.utf8_text "if") 0 = .ok none := by with_unfolding_all rfl
example : keyword (Lexical.utf8_text "if\\u{30") 0 = .error ⟨.unexpectedEndOfText, 7⟩ :=
  by with_unfolding_all rfl

end Spec.TypeScript
