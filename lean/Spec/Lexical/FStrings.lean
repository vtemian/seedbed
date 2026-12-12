import Spec.Lexical.Strings
import Spec.Lexical.Operators

namespace Spec.Lexical

open Re

def FSTRING_START : Re := seqs [fstringprefix, string_quote]

def TSTRING_START : Re := seqs [tstringprefix, string_quote]

def MAXLEVEL : Nat := 200

def MAXFSTRINGLEVEL : Nat := 150

def MAX_EXPR_NESTING : Nat := 3

structure Interpolated where
  template : Bool
  raw : Bool
  quote : Quote
  opening : Nat
  deriving DecidableEq

inductive Field where
  | expression
  | format_spec
  | resumed_format_spec
  deriving DecidableEq

inductive Open where
  | bracket (closing : TokenKind)
  | string (s : Interpolated)
  | field (part : Field)
  deriving DecidableEq

abbrev Stack := List Open

def Open.is_string : Open → Bool
  | .string _ => true
  | _ => false

def Open.is_field : Open → Bool
  | .field _ => true
  | _ => false

def open_strings (st : Stack) : Nat := st.countP Open.is_string

def depth (st : Stack) : Nat := st.countP fun o => !o.is_string

def open_fields (st : Stack) : Nat := (st.takeWhile fun o => !o.is_string).countP Open.is_field

def innermost (st : Stack) : Option Interpolated :=
  st.findSome? fun
    | .string s => some s
    | _ => none

def inside_fstring (st : Stack) : Bool := 0 < open_strings st

def f_quote (s : Interpolated) : List Nat := s.quote.text

def start_kind (s : Interpolated) : TokenKind := if s.template then .TstringStart else .FstringStart

def middle_kind (s : Interpolated) : TokenKind := if s.template then .TstringMiddle else .FstringMiddle

def end_kind (s : Interpolated) : TokenKind := if s.template then .TstringEnd else .FstringEnd

structure Middle where
  string : Interpolated
  in_field : Bool
  in_format_spec : Bool
  deriving DecidableEq

def text_mode : Stack → Option Middle
  | .string s :: _ => some ⟨s, false, false⟩
  | .field .format_spec :: rest => (innermost rest).map fun s => ⟨s, true, true⟩
  | .field .resumed_format_spec :: rest => (innermost rest).map fun s => ⟨s, true, false⟩
  | _ => none

def starts (text : String) (w : List Nat) : Bool := (ascii text).isPrefixOf w

def opens_field (m : Middle) (w : List Nat) : Bool :=
  starts "{" w && !(starts "{{" w && !m.in_format_spec)

def closes_field (m : Middle) (w : List Nat) : Bool := starts "}" w && m.in_field

def ends_middle (m : Middle) (w : List Nat) : Bool :=
  (f_quote m.string).isPrefixOf w || opens_field m w || closes_field m w

def middle_character (m : Middle) (w : List Nat) : Option Nat :=
  match w with
  | b :: _ =>
    if is '\\' b || line_end b || is '{' b || is '}' b || (f_quote m.string).isPrefixOf w then none
    else some 1
  | [] => none

def named_escape (m : Middle) (w : List Nat) : Bool := starts "\\N{" w && !m.string.raw

def middle_escape (m : Middle) (w : List Nat) : Option Nat :=
  if starts "\\{" w || starts "\\}" w then some 1
  else if named_escape m w then some 3
  else stringescapeseq.longest w

def doubled_brace (m : Middle) (w : List Nat) : Option Nat :=
  if starts "{{" w && !m.in_format_spec || starts "}}" w && !m.in_field then some 2 else none

def middle_newline (m : Middle) (w : List Nat) : Option Nat :=
  if m.string.quote.triple then newline.longest w else none

def FSTRING_MIDDLE (m : Middle) (w : List Nat) : Option Nat :=
  [middle_character m w, middle_escape m w, doubled_brace m w, middle_newline m w].findSome? id

def middle_length (m : Middle) (w : List Nat) : Nat := go w.length false w
where
  go : Nat → Bool → List Nat → Nat
    | 0, _, _ => 0
    | fuel + 1, named, w =>
      if named && starts "}" w then go fuel false (w.drop 1) + 1
      else if ends_middle m w then 0
      else
        match FSTRING_MIDDLE m w with
        | some n => go fuel (named_escape m w || named && (doubled_brace m w).isNone) (w.drop n) + n
        | none => 0

def middle_refusal (m : Middle) (i : Nat) (rest : List Nat) : Option LexError :=
  if ends_middle m rest then none
  else if starts "}" rest then some (.UnexpectedByte i)
  else if m.in_field && rest.head?.any line_end then some (.UnexpectedByte i)
  else some (.UnexpectedByte m.string.opening)

def middle_token (m : Middle) (s : List Nat) (i : Nat) : Except LexError Tok :=
  let w := s.drop i
  let n := middle_length m w
  match not_utf8 (w.take n), middle_refusal m (i + n) (w.drop n) with
  | some k, _ => .error (.UnexpectedByte (i + k))
  | none, some e => .error e
  | none, none => .ok ⟨middle_kind m.string, i, i + n⟩

def resume : Stack → Stack
  | .field .format_spec :: rest => .field .resumed_format_spec :: rest
  | st => st

def open_field (st : Stack) (i : Nat) : Except LexError (Tok × Stack) :=
  if MAX_EXPR_NESTING ≤ open_fields st then .error (.TooManyNestedFields i)
  else if MAXLEVEL ≤ depth st then .error (.TooManyNestedBrackets i)
  else .ok (⟨.Lbrace, i, i + 1⟩, .field .expression :: resume st)

def interpolated_text (st : Stack) (m : Middle) (s : List Nat) (i : Nat) :
    Except LexError (Tok × Stack) :=
  let w := s.drop i
  if (f_quote m.string).isPrefixOf w then
    if m.in_field then .error (.UnexpectedByte i)
    else .ok (⟨end_kind m.string, i, i + (f_quote m.string).length⟩, st.drop 1)
  else if opens_field m w then open_field st i
  else if closes_field m w then .ok (⟨.Rbrace, i, i + 1⟩, st.drop 1)
  else (middle_token m s i).map (·, st)

def starts_quoted (s : List Nat) (i : Nat) : Bool :=
  (opening (s.drop (i + (string_prefix (s.drop i)).length))).isSome

def fstring_start (st : Stack) (template : Bool) (s : List Nat) (i : Nat) :
    Except LexError (Tok × Stack) :=
  let p := string_prefix (s.drop i)
  match (if template then TSTRING_START else FSTRING_START).longest (s.drop i),
      opening (s.drop (i + p.length)) with
  | some n, some q =>
    if MAXFSTRINGLEVEL ≤ open_strings st + 1 then .error (.TooManyNestedStrings i)
    else
      let opened : Interpolated := ⟨template, raw_prefix p, q, i + p.length⟩
      .ok (⟨start_kind opened, i, i + n⟩, .string opened :: st)
  | _, _ => .error (.UnexpectedByte i)

def quoted (st : Stack) (s : List Nat) (i : Nat) : Except LexError (Tok × Stack) :=
  let p := string_prefix (s.drop i)
  if fstringprefix.accepts p then fstring_start st false s i
  else if tstringprefix.accepts p then fstring_start st true s i
  else (strings s i).map (·, st)

def closing_kind : TokenKind → TokenKind
  | .Lpar => .Rpar
  | .Lsqb => .Rsqb
  | _ => .Rbrace

def close_bracket (st : Stack) (kind : TokenKind) : Option Stack :=
  match st with
  | .field .expression :: rest => if kind == .Rbrace then some rest else none
  | .bracket closing :: rest => if closing == kind then some rest else none
  | _ => none

def code_symbols (st : Stack) : List (String × TokenKind) :=
  if inside_fstring st then OP else OP_outside_fields

def operators_in (st : Stack) (s : List Nat) (i : Nat) : Except LexError (Tok × Stack) :=
  match longest_symbol (code_symbols st) (s.drop i) with
  | none => .error (.UnexpectedByte i)
  | some (text, kind) =>
    let tok : Tok := ⟨kind, i, i + text.length⟩
    match kind with
    | .Lpar | .Lsqb | .Lbrace =>
      if MAXLEVEL ≤ depth st then .error (.TooManyNestedBrackets i)
      else .ok (tok, .bracket (closing_kind kind) :: st)
    | .Rpar | .Rsqb | .Rbrace =>
      match close_bracket st kind with
      | some rest => .ok (tok, rest)
      | none => .error (.UnmatchedBracket i)
    | .Colon | .ColonEqual =>
      match st with
      | .field .expression :: rest => .ok (⟨.Colon, i, i + 1⟩, .field .format_spec :: rest)
      | _ => .ok (tok, st)
    | _ => .ok (tok, st)

def open_string_at_end (st : Stack) : Option LexError :=
  (innermost st).map fun s => .UnexpectedByte s.opening

end Spec.Lexical
