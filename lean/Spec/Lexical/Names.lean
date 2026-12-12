import SeedbedPython.Funs
import Spec.Lexical.Notation
import Spec.Lexical.SourceCharacter

namespace Spec.Lexical

open seedbed_python Re

def table_ranges {n : Aeneas.Std.Usize} (table : Aeneas.Std.Array (Aeneas.Std.U32 × Aeneas.Std.U32) n) :
    List (Nat × Nat) :=
  table.val.map fun r => (r.1.val, r.2.val)

def xid_start_ranges : List (Nat × Nat) :=
  table_ranges lexer.xid.XID_START_0 ++ table_ranges lexer.xid.XID_START_1 ++
  table_ranges lexer.xid.XID_START_2 ++ table_ranges lexer.xid.XID_START_3 ++
  table_ranges lexer.xid.XID_START_4 ++ table_ranges lexer.xid.XID_START_5 ++
  table_ranges lexer.xid.XID_START_6

def xid_continue_ranges : List (Nat × Nat) :=
  table_ranges lexer.xid.XID_CONTINUE_0 ++ table_ranges lexer.xid.XID_CONTINUE_1 ++
  table_ranges lexer.xid.XID_CONTINUE_2 ++ table_ranges lexer.xid.XID_CONTINUE_3 ++
  table_ranges lexer.xid.XID_CONTINUE_4 ++ table_ranges lexer.xid.XID_CONTINUE_5 ++
  table_ranges lexer.xid.XID_CONTINUE_6 ++ table_ranges lexer.xid.XID_CONTINUE_7

def xid_start (c : Nat) : Bool := xid_start_ranges.any fun r => r.1 ≤ c && c ≤ r.2

def xid_continue (c : Nat) : Bool := xid_continue_ranges.any fun r => r.1 ≤ c && c ≤ r.2

def name_start (c : Nat) : Bool :=
  between 'a' 'z' c || between 'A' 'Z' c || is '_' c || (128 ≤ c && xid_start c)

def name_continue (c : Nat) : Bool :=
  name_start c || between '0' '9' c || (128 ≤ c && xid_continue c)

def NAME : Re := seqs [char name_start, star (char name_continue)]

def keywords : List (String × TokenKind) :=
  [ ("False", .KwFalse), ("None", .KwNone), ("True", .KwTrue), ("and", .KwAnd), ("as", .KwAs)
  , ("assert", .KwAssert), ("async", .KwAsync), ("await", .KwAwait), ("break", .KwBreak)
  , ("class", .KwClass), ("continue", .KwContinue), ("def", .KwDef), ("del", .KwDel)
  , ("elif", .KwElif), ("else", .KwElse), ("except", .KwExcept), ("finally", .KwFinally)
  , ("for", .KwFor), ("from", .KwFrom), ("global", .KwGlobal), ("if", .KwIf)
  , ("import", .KwImport), ("in", .KwIn), ("is", .KwIs), ("lambda", .KwLambda)
  , ("nonlocal", .KwNonlocal), ("not", .KwNot), ("or", .KwOr), ("pass", .KwPass)
  , ("raise", .KwRaise), ("return", .KwReturn), ("try", .KwTry), ("while", .KwWhile)
  , ("with", .KwWith), ("yield", .KwYield) ]

def soft_keywords : List String := ["match", "case", "_", "type"]

def name_kind (text : List Nat) : TokenKind :=
  match keywords.find? fun k => ascii k.1 == text with
  | some k => k.2
  | none => .Name

def identifiers (s : List Nat) (i : Nat) : Except LexError Tok :=
  let w := s.drop i
  let cs := characters w
  match NAME.longest (cs.map Prod.fst) with
  | none => .error (.UnexpectedByte i)
  | some n =>
    let width := ((cs.take n).map Prod.snd).sum
    .ok ⟨name_kind (w.take width), i, i + width⟩

end Spec.Lexical
