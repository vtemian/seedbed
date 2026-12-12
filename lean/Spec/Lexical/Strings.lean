import Spec.Lexical.Notation
import Spec.Lexical.SourceCharacter

namespace Spec.Lexical

open Re

def lower (b : Nat) : Nat := if between 'A' 'Z' b then b + 32 else b

def case_insensitive (words : List String) : Re :=
  alts (words.map fun word => seqs (word.toList.map fun ch => .char fun b => lower b == ch.toNat))

def stringprefix : Re := case_insensitive ["r", "u", "b", "br", "rb"]

def fstringprefix : Re := case_insensitive ["f", "fr", "rf"]

def tstringprefix : Re := case_insensitive ["t", "tr", "rt"]

def prefix_letter (b : Nat) : Bool := oneOf "bBrRuUfFtT" b

def distinct_prefix_letters (p : List Nat) : Bool := p.all prefix_letter && decide (p.map lower).Nodup

def string_prefix (w : List Nat) : List Nat :=
  (((List.range 6).map w.take).filter distinct_prefix_letters).getLast?.getD []

def string_quote : Re := alts [lit "'", lit "\"", lit "'''", lit "\"\"\""]

structure Quote where
  char : Nat
  triple : Bool
  deriving DecidableEq

def Quote.text (q : Quote) : List Nat := List.replicate (if q.triple then 3 else 1) q.char

def opening (w : List Nat) : Option Quote :=
  match string_quote.longest w, w with
  | some n, q :: _ => some ⟨q, n == 3⟩
  | _, _ => none

def line_end (b : Nat) : Bool := is '\n' b || is '\r' b

def newline : Re := alts [lit "\r\n", lit "\r", lit "\n"]

def stringescapeseq : Re := seqs [lit "\\", alts [newline, char fun _ => true]]

def stringchar (q : Nat) : Re := char fun b => !is '\\' b && !line_end b && b != q

def stringitem (q : Nat) : Re := alts [stringchar q, stringescapeseq]

def longstringitem (q : Nat) : Re := alts [stringitem q, newline]

def shortstring (q : Nat) : Re := seqs [char (· == q), star (stringitem q), char (· == q)]

def longstring (q : Nat) : Re :=
  let quote := char (· == q)
  let item := longstringitem q
  seqs [ quote, quote, quote, star (alts [item, seqs [quote, item], seqs [quote, quote, item]])
       , quote, quote, quote ]

def stringcontent (q : Quote) : Re := if q.triple then longstring q.char else shortstring q.char

def reach (body : Re) (w : List Nat) : Nat := (body.longest w).getD (body.scanned w)

def not_ascii (w : List Nat) : Option Nat := w.findIdx? (0x80 ≤ ·)

def not_utf8 (w : List Nat) : Option Nat :=
  let width := ((characters w).map Prod.snd).sum
  if width < w.length then some width else none

def bytes_prefix (p : List Nat) : Bool := p.any (oneOf "bB")

def raw_prefix (p : List Nat) : Bool := p.any (oneOf "rR")

def incompatible_prefix (p : List Nat) : Bool := !(p.isEmpty || stringprefix.accepts p)

def held_characters (p : List Nat) (read : List Nat) : Option Nat :=
  if bytes_prefix p then not_ascii read else not_utf8 read

def unterminated (body : Re) (w : List Nat) : Bool := (body.longest w).isNone

def strings (s : List Nat) (i : Nat) : Except LexError Tok :=
  let p := string_prefix (s.drop i)
  let j := i + p.length
  let w := s.drop j
  match opening w with
  | none => .error (.UnexpectedByte i)
  | some q =>
    let body := stringcontent q
    let refusal :=
      [ if incompatible_prefix p then some i else none
      , (held_characters p (w.take (reach body w))).map (j + ·)
      , if unterminated body w then some j else none ].findSome? id
    match refusal with
    | some k => .error (.UnexpectedByte k)
    | none => .ok ⟨.String, i, j + reach body w⟩

end Spec.Lexical
