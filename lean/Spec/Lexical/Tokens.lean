import Spec.Lexical.Names
import Spec.Lexical.Encoding

namespace Spec.Lexical

structure State where
  pos : Nat
  indents : List Column
  stack : Stack
  at_line_start : Bool
  line_has_token : Bool
  toks : List Tok

def State.emit (st : State) (r : Tok × Stack) : State :=
  { st with pos := r.1.stop, stack := r.2, toks := st.toks ++ [r.1], line_has_token := true }

def line_start (s : List Nat) (st : State) : Except LexError State := do
  let l ← leading_whitespace s s.length ⟨st.pos, st.pos, Column.zero, 0⟩
  if blank_lines s l.stop then pure { st with pos := l.stop }
  else
    let (toks, indents) ← indentation st.indents l
    pure { st with pos := l.stop, indents := indents, toks := st.toks ++ toks }

def comment (s : List Nat) (st : State) : State :=
  let stop := st.pos + (comments.longest (s.drop st.pos)).getD 1
  { st with pos := stop, toks := st.toks ++ [⟨.Comment, st.pos, stop⟩] }

def newline_token (s : List Nat) (st : State) : State :=
  let stop := st.pos + (newline.longest (s.drop st.pos)).getD 1
  { st with pos := stop, at_line_start := true, line_has_token := false,
            toks := st.toks ++ [⟨logical_lines st.stack st.line_has_token, st.pos, stop⟩] }

def starts_name (w : List Nat) : Bool :=
  w.head?.any fun b => 0x80 ≤ b || between 'a' 'z' b || between 'A' 'Z' b || is '_' b

def starts_number (w : List Nat) : Bool :=
  match w with
  | b :: rest => between '0' '9' b || is '.' b && rest.head?.any (between '0' '9')
  | [] => false

def next_token (s : List Nat) (st : State) : Except LexError State :=
  let i := st.pos
  let w := s.drop i
  if starts_quoted s i then (quoted st.stack s i).map st.emit
  else if starts_name w then (identifiers s i).map fun t => st.emit (t, st.stack)
  else if starts_number w then (numbers s i).map fun t => st.emit (t, st.stack)
  else if starts "#" w then .ok (comment s st)
  else if w.head?.any line_end then .ok (newline_token s st)
  else (operators_in st.stack s i).map st.emit

def code_step (s : List Nat) (st : State) : Except LexError State := do
  let st ← if st.at_line_start && !implicit_joining st.stack then line_start s st else pure st
  let pos ← between_tokens s s.length st.pos
  let st := { st with pos := pos, at_line_start := false }
  if pos < s.length then next_token s st else pure st

def step (s : List Nat) (st : State) : Except LexError State :=
  match text_mode st.stack with
  | some m => (interpolated_text st.stack m s st.pos).map st.emit
  | none => code_step s st

def endmarker_token (s : List Nat) (st : State) : Except LexError (List Tok) :=
  let n := s.length
  match open_string_at_end st.stack with
  | some e => .error e
  | none =>
    if implicit_joining st.stack then .error (.UnclosedBracket n)
    else
      let terminator :=
        if st.line_has_token || implicit_terminator (s.drop (text_start s)) then
          [⟨logical_lines st.stack st.line_has_token, n, n⟩]
        else []
      .ok (st.toks ++ terminator ++ dedents_at_end st.indents n ++ [⟨.EndOfFile, n, n⟩])

def run (s : List Nat) : Nat → State → Except LexError (List Tok)
  | 0, st => endmarker_token s st
  | fuel + 1, st => if st.pos < s.length then (step s st).bind (run s fuel) else endmarker_token s st

def start (s : List Nat) : State :=
  let i := text_start s
  { pos := i, indents := [Column.zero], stack := [], at_line_start := true, line_has_token := false,
    toks := if 0 < i then [⟨.ByteOrderMark, 0, i⟩] else [] }

def tokens (s : List Nat) : Except LexError (List Tok) :=
  match lexical_source_character s with
  | some e => .error e
  | none =>
    match encodings s with
    | some e => .error e
    | none => run s s.length (start s)

end Spec.Lexical
