import Spec.Lexical.Notation

namespace Spec.Lexical

open Re

def digit : Re := range '0' '9'

def nonzerodigit : Re := range '1' '9'

def bindigit : Re := alts [lit "0", lit "1"]

def octdigit : Re := range '0' '7'

def hexdigit : Re := alts [digit, range 'a' 'f', range 'A' 'F']

def decinteger : Re := seqs [nonzerodigit, star (seqs [opt (lit "_"), digit])]

def bininteger : Re := seqs [lit "0", alts [lit "b", lit "B"], plus (seqs [opt (lit "_"), bindigit])]

def octinteger : Re := seqs [lit "0", alts [lit "o", lit "O"], plus (seqs [opt (lit "_"), octdigit])]

def hexinteger : Re := seqs [lit "0", alts [lit "x", lit "X"], plus (seqs [opt (lit "_"), hexdigit])]

def zerointeger : Re := seqs [plus (lit "0"), star (seqs [opt (lit "_"), lit "0"])]

def integer : Re := alts [decinteger, bininteger, octinteger, hexinteger, zerointeger]

def digitpart : Re := seqs [digit, star (seqs [opt (lit "_"), digit])]

def exponent : Re := seqs [alts [lit "e", lit "E"], opt (alts [lit "+", lit "-"]), digitpart]

def floatnumber : Re := alts
  [ seqs [digitpart, lit ".", opt digitpart, opt exponent]
  , seqs [lit ".", digitpart, opt exponent]
  , seqs [digitpart, exponent] ]

def imagnumber : Re := seqs [alts [floatnumber, digitpart], alts [lit "j", lit "J"]]

def NUMBER : Re := alts [integer, floatnumber, imagnumber]

def number_as_read : Re := alts [NUMBER, digitpart]

def base_prefix : Re :=
  seqs [lit "0", alts [lit "b", lit "B", lit "o", lit "O", lit "x", lit "X"], opt (lit "_")]

def exponent_sign : Re :=
  seqs [ alts [digitpart, seqs [digitpart, lit ".", opt digitpart], seqs [lit ".", digitpart]]
       , alts [lit "e", lit "E"], alts [lit "+", lit "-"] ]

def committed (form : Re) (w : List Nat) (n : Nat) : Option Nat :=
  match form.longest w with
  | some k => if n < k then some k else none
  | none => none

def underscore_between_digits (w : List Nat) (n : Nat) : Option Nat :=
  if w[n]?.any (is '_') then some n else none

def leading_zeros (w : List Nat) (n : Nat) : Option Nat :=
  if NUMBER.accepts (w.take n) || w[n]?.any (oneOf ".eEjJ") then none else some 0

def ascii_name_character (b : Nat) : Bool :=
  between 'a' 'z' b || between 'A' 'Z' b || between '0' '9' b || is '_' b

def potential_identifier_character (b : Nat) : Bool := ascii_name_character b || 128 ≤ b

def keyword_after_number (w : List Nat) : Bool :=
  ["and", "else", "for", "not", "or"].any (fun word =>
    (ascii word).isPrefixOf w && !(w[word.length]?.any potential_identifier_character)) ||
  ["if", "in", "is"].any fun word => (ascii word).isPrefixOf w

def end_of_number (w : List Nat) (n : Nat) : Option Nat :=
  if w[n]?.any ascii_name_character && !keyword_after_number (w.drop n) then some n else none

def number_refusal (w : List Nat) (n : Nat) : Option Nat :=
  [ committed base_prefix w n, committed exponent_sign w n, underscore_between_digits w n
  , leading_zeros w n, end_of_number w n ].findSome? id

def numbers (s : List Nat) (i : Nat) : Except LexError Tok :=
  let w := s.drop i
  match number_as_read.longest w with
  | none => .error (.UnexpectedByte i)
  | some n =>
    match number_refusal w n with
    | some k => .error (.UnexpectedByte (i + k))
    | none => .ok ⟨.Number, i, i + n⟩

end Spec.Lexical
