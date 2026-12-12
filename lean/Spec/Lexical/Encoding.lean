import Spec.Lexical.LineStructure
import Spec.Lexical.Numbers

namespace Spec.Lexical

open Re

def source_character (c : Nat) : Bool := c != 0

def lexical_source_character (s : List Nat) : Option LexError :=
  let cs := characters s
  match cs.findIdx? fun c => !source_character c.1 with
  | some k => some (.NullByte ((cs.take k).map Prod.snd).sum)
  | none => (not_utf8 s).map .UnexpectedByte

def byte_order_mark : List Nat := [0xEF, 0xBB, 0xBF]

def text_start (s : List Nat) : Nat := if byte_order_mark.isPrefixOf s then byte_order_mark.length else 0

def encoding_name_character (b : Nat) : Bool := ascii_name_character b || oneOf "-." b

def coding_at (w : List Nat) : Option Nat :=
  let k := 7 + ((w.drop 7).takeWhile fun b => oneOf " \t" b).length
  if starts "coding" w && (w.drop 6).head?.any (oneOf ":=") &&
      (w.drop k).head?.any encoding_name_character then some k
  else none

def encoding_declaration (line : List Nat) : Option Nat :=
  let hash := (line.takeWhile whitespace).length
  if (line.drop hash).head? == some 35 then
    (List.range line.length).findSome? fun p =>
      if hash < p then (coding_at (line.drop p)).map (p + ·) else none
  else none

def comment_only_line (line : List Nat) : Bool :=
  match line.dropWhile whitespace with
  | b :: _ => is '#' b || is '\r' b
  | [] => true

def normal_utf_8 : Re :=
  seqs [ case_insensitive ["utf"], char (oneOf "-_"), lit "8"
       , opt (seqs [char (oneOf "-_"), star (char fun _ => true)]) ]

def utf8_alias : Re := case_insensitive ["utf8"]

def declaration_at (s : List Nat) : Option Nat :=
  let start := text_start s
  let w := s.drop start
  let first := w.takeWhile (· != 10)
  let second := (w.drop (first.length + 1)).takeWhile (· != 10)
  match encoding_declaration first with
  | some k => some (start + k)
  | none =>
    if comment_only_line first && first.length < w.length then
      (encoding_declaration second).map (start + first.length + 1 + ·)
    else none

def utf_8_declared (s : List Nat) (p : Nat) : Bool :=
  let declared := (s.drop p).takeWhile encoding_name_character
  normal_utf_8.accepts declared || text_start s == 0 && utf8_alias.accepts declared

def encodings (s : List Nat) : Option LexError :=
  match declaration_at s with
  | some p => if utf_8_declared s p then none else some (.UnsupportedEncoding p)
  | none => none

end Spec.Lexical
