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

def aliasCp (state byte : Nat) : Nat :=
  bif state == 15 then bif byte == 112 || byte == 80 then 16 else 22
  else bif state == 16 then bif byte == 54 then 17 else 22
  else bif state == 17 then bif byte == 53 then 18 else 22
  else bif state == 18 then bif byte == 48 then 19 else 22
  else bif state == 19 then bif byte == 48 then 20 else 22
  else bif state == 20 then bif byte == 49 then 21 else 22
  else bif state == 21 then bif byte == 45 || byte == 95 then 21 else 22
  else 22

def aliasUcs (state byte : Nat) : Nat :=
  let sep := byte == 45 || byte == 95
  let u := byte == 117 || byte == 85
  bif state == 9 then bif sep then 10 else bif byte == 46 then 11 else 22
  else bif state == 10 then bif sep then 10 else bif u then 12 else 22
  else bif state == 11 then bif u then 12 else 22
  else bif state == 12 then bif byte == 99 || byte == 67 then 13 else 22
  else bif state == 13 then bif byte == 115 || byte == 83 then 14 else 22
  else bif state == 14 then bif byte == 50 || byte == 52 then 21 else 22
  else aliasCp state byte

def aliasStep (state byte : Nat) : Nat :=
  let sep := byte == 45 || byte == 95
  bif state == 0 then
    bif sep then 0 else bif byte == 117 || byte == 85 then 1 else bif byte == 99 || byte == 67 then 15 else 22
  else bif state == 1 then bif byte == 116 || byte == 84 then 2 else bif byte == 56 then 21 else 22
  else bif state == 2 then bif byte == 102 || byte == 70 then 3 else 22
  else bif state == 3 then bif sep then 4 else bif byte == 56 then 9 else 22
  else bif state == 4 then bif sep then 4 else bif byte == 56 then 5 else 22
  else bif state == 5 then bif sep then 6 else 22
  else bif state == 6 then bif sep then 6 else bif byte == 115 || byte == 83 then 7 else 22
  else bif state == 7 then bif byte == 105 || byte == 73 then 8 else 22
  else bif state == 8 then bif byte == 103 || byte == 71 then 21 else 22
  else aliasUcs state byte

def aliasAccept (state : Nat) : Bool :=
  state == 3 || state == 4 || state == 5 || state == 6 || state == 9 || state == 10 || state == 21

def aliasPhase (w : List Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => aliasStep (aliasPhase w i d) (w.getD (i + d) 0)

@[simp] theorem aliasPhase_zero (w : List Nat) (i : Nat) : aliasPhase w i 0 = 0 := rfl

@[simp] theorem aliasPhase_succ (w : List Nat) (i d : Nat) :
    aliasPhase w i (d + 1) = aliasStep (aliasPhase w i d) (w.getD (i + d) 0) := rfl

def utf8_alias (w : List Nat) : Bool := aliasAccept (aliasPhase w 0 w.length)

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
  normal_utf_8.accepts declared || text_start s == 0 && utf8_alias declared

def encodings (s : List Nat) : Option LexError :=
  match declaration_at s with
  | some p => if utf_8_declared s p then none else some (.UnsupportedEncoding p)
  | none => none

end Spec.Lexical
