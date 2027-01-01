import Spec.Rust.Function

open Spec.Rust

def kindName : TokenKind → String
  | .bom => "bom"
  | .shebang => "shebang"
  | .whitespace => "whitespace"
  | .line .ordinary => "line"
  | .line .inner => "line_inner"
  | .line .outer => "line_outer"
  | .block .ordinary => "block"
  | .block .inner => "block_inner"
  | .block .outer => "block_outer"
  | .word => "word"
  | .openParen => "open_paren"
  | .closeParen => "close_paren"
  | .openBracket => "open_bracket"
  | .closeBracket => "close_bracket"
  | .openBrace => "open_brace"
  | .closeBrace => "close_brace"
  | .eof => "eof"

def expectedName : Initial.Terminal → String
  | .keywordFn => "expected_keyword_fn"
  | .nameMain => "expected_name_main"
  | .openParen => "expected_open_paren"
  | .closeParen => "expected_close_paren"
  | .openBrace => "expected_open_brace"
  | .closeBrace => "expected_close_brace"
  | .eof => "expected_eof"

def issueName : LexIssue → String
  | .bareCr => "bare_cr"
  | .unterminated .ordinary => "unterminated"
  | .unterminated .inner => "unterminated_inner"
  | .unterminated .outer => "unterminated_outer"
  | .invalidUtf8 => "invalid_utf8"
  | .unsupported => "unsupported"
  | .sourceTooLong => "source_too_long"
  | .tokenLimit => "token_limit"

def field (label : String) (s : Span) : String := s!"{label} {s.start} {s.stop}"

def stream (ts : List Token) : List String := ts.map fun t => field (kindName t.kind) t.span

def rows (src : Source) (limit : Nat) : IO (List String) := do
  let maxIndex := USize.size - 1
  match Initial.parseInitial src maxIndex limit with
  | .ok f =>
    let item := f.item
    return stream f.tokens ++ [
      field "file" f.span, field "item" item.span, field "keyword" item.keyword,
      field "name" item.name, field "parameters" item.parameters,
      field "body" item.body, field "end" f.eof]
  | .error (.lexical e) => return [field (issueName e.issue) ⟨e.start, e.stop⟩]
  | .error (.expected want found) =>
    let .ok ts := tokenizeInitial src maxIndex limit
      | throw (IO.userError "Unexpected tokenization failure")
    return stream ts ++ [field (expectedName want) found]
  | .error .invalidStream => throw (IO.userError "Invalid token stream")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (limit :: src) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Malformed request {line}")
    unless limit < USize.size && src.all (· < 256) do
      throw (IO.userError s!"Out of range {line}")
    IO.println (String.intercalate "|" (← rows src limit))
