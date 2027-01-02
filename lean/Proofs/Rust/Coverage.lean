import Proofs.Rust.Block
import Proofs.Rust.Character
import Proofs.Rust.Collect
import Proofs.Rust.Cursor
import Proofs.Rust.Function
import Proofs.Rust.Identifier
import Proofs.Rust.Initial
import Proofs.Rust.Input
import Proofs.Rust.Lifetime
import Proofs.Rust.Line
import Proofs.Rust.Nesting
import Proofs.Rust.Parser
import Proofs.Rust.Raw
import Proofs.Rust.Shebang
import Proofs.Rust.Source
import Proofs.Rust.Spelling
import Proofs.Rust.Stream
import Proofs.Rust.Terminal
import Proofs.Rust.Token
import Proofs.Rust.Trivia
import Proofs.Rust.Unicode
import Proofs.Rust.Utf8
import Proofs.Rust.Validation
import Proofs.Rust.Whitespace
import Proofs.Rust.Word
open Aeneas Aeneas.Std Result

namespace seedbed_rust

theorem coverage.read_byte : ∀ (src : Slice U8) (pos : Usize),
    input.read_byte src pos ⦃ r =>
      r.map specByteStep = Spec.Rust.readByte (specSource src) pos.val ⦄ :=
  @input.read_byte_spec

theorem coverage.normalized_byte : ∀ (src : Slice U8) (pos : Usize),
    input.normalized_byte src pos ⦃ r =>
      r.map specByteStep = Spec.Rust.normalizedByte (specSource src) pos.val ⦄ :=
  @input.normalized_byte_spec

theorem coverage.tail_byte : ∀ (src : Slice U8) (pos : Usize),
    input.utf8.tail_byte src pos ⦃ r => r.val = Spec.Rust.tailByte (specSource src) pos.val ⦄ :=
  @input.utf8.tail_byte_spec

theorem coverage.continuation : ∀ (b : U8),
    input.utf8.continuation b ⦃ r => r = true ↔ Spec.Rust.continuation b.val ⦄ :=
  @input.utf8.continuation_spec

theorem coverage.second_allowed : ∀ (a b : U8),
    input.utf8.second_allowed a b ⦃ r => r = true ↔ Spec.Rust.secondAllowed a.val b.val ⦄ :=
  @input.utf8.second_allowed_spec

theorem coverage.decode_at : ∀ (src : Slice U8) (pos : Usize),
    input.utf8.decode_at src pos ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = Spec.Rust.decodeAt (specSource src) pos.val ⦄ :=
  @input.utf8.decode_at_spec

theorem coverage.validate_utf8_loop : ∀ (src : Slice U8) (pos : Usize),
    input.utf8.validate_utf8_loop src pos ⦃ r =>
      input.utf8.specValidation r = Spec.Rust.validateFrom (specSource src) pos.val ⦄ :=
  @input.utf8.validate_utf8_loop_spec

theorem coverage.validate_utf8 : ∀ (src : Slice U8),
    input.utf8.validate_utf8 src ⦃ r =>
      input.utf8.specValidation r = Spec.Rust.validateUtf8 (specSource src) ⦄ :=
  @input.utf8.validate_utf8_spec

theorem coverage.source_start : ∀ (src : Slice U8),
    input.source_start src ⦃ r => input.specStart r = Spec.Rust.sourceStart (specSource src) ⦄ :=
  @input.source_start_spec

theorem coverage.read_character : ∀ (src : Slice U8) (pos : Usize),
    input.read_character src pos ⦃ r =>
      input.specCharacter r = Spec.Rust.readCharacter (specSource src) pos.val ⦄ :=
  @input.read_character_spec

theorem coverage.whitespace : ∀ (value : U32),
    whitespace.whitespace value ⦃ r => r = Spec.Rust.whitespace value.val ⦄ :=
  @whitespace.whitespace_spec

theorem coverage.whitespace_end_loop : ∀ (src : Slice U8) (pos : Usize),
    whitespace.whitespace_end_loop pos src ⦃ r =>
      r.val = Spec.Rust.whitespaceEnd (specSource src) pos.val ⦄ :=
  @whitespace.whitespace_end_loop_spec

theorem coverage.whitespace_end : ∀ (src : Slice U8) (pos : Usize),
    whitespace.whitespace_end src pos ⦃ r =>
      r.val = Spec.Rust.whitespaceEnd (specSource src) pos.val ⦄ :=
  @whitespace.whitespace_end_spec

theorem coverage.line_end_loop : ∀ (src : Slice U8) (pos : Usize) (doc : Bool),
    line.line_end_loop pos src doc ⦃ r =>
      input.specStart r = Spec.Rust.lineEnd (specSource src) pos.val doc ⦄ :=
  @line.line_end_loop_spec

theorem coverage.line_end : ∀ (src : Slice U8) (pos : Usize) (doc : Bool),
    line.line_end src pos doc ⦃ r =>
      input.specStart r = Spec.Rust.lineEnd (specSource src) pos.val doc ⦄ :=
  @line.line_end_spec

theorem coverage.after_byte : ∀ (src : Slice U8) (pos : Usize) (byte : U8),
    line.after_byte src pos byte ⦃ r =>
      r.map (·.val) = Spec.Rust.afterByte (specSource src) pos.val byte.val ⦄ :=
  @line.after_byte_spec

theorem coverage.line_style : ∀ (src : Slice U8) (body : Usize),
    line.line_style src body ⦃ r => line.specStyle r = Spec.Rust.lineStyle (specSource src) body.val ⦄ :=
  @line.line_style_spec

theorem coverage.line_comment : ∀ (src : Slice U8) (pos : Usize),
    line.line_comment src pos ⦃ r => line.specComment r = Spec.Rust.lineComment (specSource src) pos.val ⦄ :=
  @line.line_comment_spec

theorem coverage.first_bare_cr_loop : ∀ (src : Slice U8) (pos stop : Usize),
    line.first_bare_cr_loop src pos stop ⦃ r =>
      r.map (·.val) = Spec.Rust.firstBareCr (specSource src) pos.val stop.val ⦄ :=
  @line.first_bare_cr_loop_spec

theorem coverage.first_bare_cr : ∀ (src : Slice U8) (pos stop : Usize),
    line.first_bare_cr src pos stop ⦃ r =>
      r.map (·.val) = Spec.Rust.firstBareCr (specSource src) pos.val stop.val ⦄ :=
  @line.first_bare_cr_spec

theorem coverage.after_pair : ∀ (src : Slice U8) (pos : Usize) (a b : U8),
    block.after_pair src pos a b ⦃ r =>
      r.map (·.val) = Spec.Rust.afterPair (specSource src) pos.val a.val b.val ⦄ :=
  @block.after_pair_spec

theorem coverage.block_end_loop : ∀ (src : Slice U8) (pos depth : Usize)
    (_ : 2 * depth.val ≤ pos.val),
    block.block_end_loop src pos depth ⦃ r =>
      r.map (·.val) = Spec.Rust.blockEnd (specSource src) pos.val depth.val ⦄ :=
  @block.block_end_loop_spec

theorem coverage.block_end : ∀ (src : Slice U8) (pos : Usize),
    block.block_end src pos ⦃ r =>
      r.map (·.val) = Spec.Rust.blockEnd (specSource src) pos.val 0 ⦄ :=
  @block.block_end_spec

theorem coverage.block_style : ∀ (src : Slice U8) (body : Usize),
    block.block_style src body ⦃ r =>
      line.specStyle r = Spec.Rust.blockStyle (specSource src) body.val ⦄ :=
  @block.block_style_spec

theorem coverage.block_comment : ∀ (src : Slice U8) (pos : Usize),
    block.block_comment src pos ⦃ r =>
      block.specBlock r = Spec.Rust.blockComment (specSource src) pos.val ⦄ :=
  @block.block_comment_spec

theorem coverage.scan_trivia : ∀ (src : Slice U8) (pos : Usize),
    trivia.scan_trivia src pos ⦃ r =>
      token.specScan pos r = Spec.Rust.triviaToken (specSource src) pos.val ⦄ :=
  @trivia.scan_trivia_spec

theorem coverage.trivia_step : ∀ (src : Slice U8) (pos : Usize),
    trivia.trivia_step src pos ⦃ r => r.val = Spec.Rust.triviaStep (specSource src) pos.val ⦄ :=
  @trivia.trivia_step_spec

theorem coverage.trivia_end_loop : ∀ (src : Slice U8) (pos : Usize),
    trivia.trivia_end_loop src pos ⦃ r =>
      r.val = Spec.Rust.triviaEnd (specSource src) pos.val ⦄ :=
  @trivia.trivia_end_loop_spec

theorem coverage.trivia_end : ∀ (src : Slice U8) (pos : Usize),
    trivia.trivia_end src pos ⦃ r => r.val = Spec.Rust.triviaEnd (specSource src) pos.val ⦄ :=
  @trivia.trivia_end_spec

theorem coverage.shebang_end : ∀ (src : Slice U8) (start : Usize),
    shebang.shebang_end src start ⦃ r =>
      r.val = Spec.Rust.shebangEnd (specSource src) start.val ⦄ :=
  @shebang.shebang_end_spec

theorem coverage.source_prefix : ∀ (src : Slice U8),
    shebang.source_prefix src ⦃ r =>
      shebang.specPrefix r = Spec.Rust.sourcePrefix (specSource src) ⦄ :=
  @shebang.source_prefix_spec

theorem coverage.pack_token : ∀ (kind : token.TokenKind) (stop : Usize),
    token.pack_token kind stop ⦃ r =>
      r.map token.specEntry = Spec.Rust.packToken (token.specKind kind) stop.val ⦄ :=
  @token.pack_token_spec

theorem coverage.token_span : ∀ (tokens : Slice token.Token) (index : Usize),
    token.token_span tokens index ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) =
        Spec.Rust.tokenSpan (tokens.val.map token.specEntry) index.val ⦄ :=
  @token.token_span_spec

theorem coverage.ascii_word_byte : ∀ (byte : U8) (first : Bool),
    word.ascii_word_byte byte first ⦃ r => r = Spec.Rust.asciiWordByte byte.val first ⦄ :=
  @word.ascii_word_byte_spec

theorem coverage.ascii_word_end_loop : ∀ (src : Slice U8) (pos : Usize) (first : Bool),
    word.ascii_word_end_loop src pos first ⦃ r =>
      r.val = Spec.Rust.asciiWordEnd (specSource src) pos.val first ⦄ :=
  @word.ascii_word_end_loop_spec

theorem coverage.ascii_word_end : ∀ (src : Slice U8) (pos : Usize),
    word.ascii_word_end src pos ⦃ r =>
      r.val = Spec.Rust.asciiWordEnd (specSource src) pos.val true ⦄ :=
  @word.ascii_word_end_spec

theorem coverage.delimiter : ∀ (byte : U8),
    initial.delimiter byte ⦃ r => r.map token.specKind = Spec.Rust.delimiter byte.val ⦄ :=
  @initial.delimiter_spec

theorem coverage.scan_initial : ∀ (src : Slice U8) (pos : Usize),
    initial.scan_initial src pos ⦃ r =>
      token.specScan pos r = Spec.Rust.scanInitial (specSource src) pos.val ⦄ :=
  @initial.scan_initial_spec

theorem coverage.stream_token : ∀ (src : Slice U8) (header : Usize × Usize) (pos : Usize),
    pos.val ≤ src.length →
    stream.stream_token src header pos ⦃ r =>
      stream.specStep pos r = Spec.Rust.streamToken (specSource src) (stream.specHeader header)
        pos.val ⦄ :=
  @stream.stream_token_spec

theorem coverage.tokenize_initial_loop : ∀ (src : Slice U8) (header : Usize × Usize)
    (ts : stream.Tokens) (pos remaining : Usize), src.length ≤ 0xFFFF_FFFF →
    header.1.val ≤ header.2.val ∧ header.2.val ≤ src.length →
    pos.val ≤ src.length → ts.val.length + remaining.val ≤ Usize.max →
    stream.tokenize_initial_loop src header ts pos remaining ⦃ r =>
      stream.compact r = stream.appendStream ts (Spec.Rust.streamFrom (specSource src)
        (stream.specHeader header) pos.val remaining.val) ⦄ :=
  @stream.tokenize_initial_loop_spec

theorem coverage.tokenize_initial : ∀ (src : Slice U8) (limit : Usize),
    stream.tokenize_initial src limit ⦃ r =>
      stream.specOutput r = Spec.Rust.tokenizeInitial (specSource src) Usize.max limit.val ⦄ :=
  @stream.tokenize_initial_spec

theorem coverage.significant : ∀ (kind : token.TokenKind),
    cursor.significant kind ⦃ r => r = Spec.Rust.significant (token.specKind kind) ⦄ :=
  @cursor.significant_spec

theorem coverage.next_significant_loop : ∀ (ts : Slice token.Token) (pos : Usize),
    cursor.next_significant_loop ts pos ⦃ r =>
      r.val = Spec.Rust.nextSignificant (cursor.specTokens ts) pos.val ⦄ :=
  @cursor.next_significant_loop_spec

theorem coverage.next_significant : ∀ (ts : Slice token.Token) (pos : Usize),
    cursor.next_significant ts pos ⦃ r =>
      r.val = Spec.Rust.nextSignificant (cursor.specTokens ts) pos.val ⦄ :=
  @cursor.next_significant_spec

theorem coverage.byte_index : ∀ (offset : U32),
    spelling.byte_index offset ⦃ r => r.val = Spec.Rust.byteIndex ⟨offset.bv⟩ ⦄ :=
  @spelling.byte_index_spec

theorem coverage.equal_bytes : ∀ (left right : Slice U8),
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8).eq left right ⦃ r =>
      r = Spec.Rust.equalBytes (specSource left) (specSource right) ⦄ :=
  @Slice.Insts.CoreCmpPartialEqSlice_spec

theorem coverage.spells : ∀ (src : Slice U8) (start stop : U32) (key : Slice U8),
    spelling.spells src start stop key ⦃ r =>
      r = Spec.Rust.spells (specSource src) start.val stop.val (specSource key) ⦄ :=
  @spelling.spells_spec

theorem coverage.accepts_initial : ∀ (src : Slice U8) (kind : token.TokenKind)
    (span : terminal.Span) (want : terminal.InitialTerminal),
    terminal.accepts_initial src kind span want ⦃ r =>
      r = Spec.Rust.Initial.accepts (specSource src) (token.specKind kind)
        (terminal.specSpan span) (terminal.specWant want) ⦄ :=
  @terminal.accepts_initial_spec

theorem coverage.demand_initial : ∀ (src : Slice U8) (ts : Slice token.Token) (pos : Usize)
    (want : terminal.InitialTerminal),
    terminal.demand_initial src ts pos want ⦃ r =>
      terminal.specReply (cursor.specTokens ts) r = Spec.Rust.Initial.demand (specSource src)
        (Spec.Rust.visibleSuffix (cursor.specTokens ts) pos.val) (terminal.specWant want) ∧
      terminal.exactIndex (cursor.specTokens ts) pos.val r ⦄ :=
  @terminal.demand_initial_spec

theorem coverage.initial_function_span : ∀ (f : parser.InitialFunction),
    parser.InitialFunction.span f ⦃ r =>
      terminal.specSpan r = Spec.Rust.Initial.Function.span (parser.specFunction f) ⦄ :=
  @parser.InitialFunction.span_spec

theorem coverage.initial_file_span : ∀ (f : parser.InitialFile),
    parser.InitialFile.span f ⦃ r =>
      terminal.specSpan r = Spec.Rust.Initial.File.span (parser.specFile f) ⦄ :=
  @parser.InitialFile.span_spec

theorem coverage.parse_initial : ∀ (src : Slice U8) (limit : Usize),
    parser.parse_initial src limit ⦃ r =>
      parser.specParse r = Spec.Rust.Initial.parseInitial (specSource src) Usize.max limit.val ⦄ :=
  @parser.parse_initial_spec

open unicode in
theorem coverage.in_ranges_loop : ∀ (rs : Slice (U32 × U32)) (code : U32) (lo hi : Usize),
    Ordered (intervals rs.val) → lo.val ≤ hi.val → hi.val ≤ rs.length →
    Window (intervals rs.val) code.val lo.val hi.val →
    in_ranges_loop rs code lo hi ⦃ r => r = Spec.Rust.inRanges code.val (intervals rs.val) ⦄ :=
  @in_ranges_loop_spec

open unicode in
theorem coverage.in_ranges : ∀ (rs : Slice (U32 × U32)) (code : U32),
    Ordered (intervals rs.val) →
    in_ranges rs code ⦃ r => r = Spec.Rust.inRanges code.val (intervals rs.val) ⦄ :=
  @in_ranges_spec

open unicode unicode.tables Spec.Rust in
theorem coverage.start_pages :
    (START.val.flatMap fun p => intervals p.val) = xidStartRanges.take 600 := START_spec

open unicode unicode.tables Spec.Rust in
theorem coverage.start_end : intervals START_END.val = xidStartRanges.drop 600 := START_END_spec

open unicode unicode.tables Spec.Rust in
theorem coverage.continue_pages :
    (CONTINUE.val.flatMap fun p => intervals p.val) = xidContinueRanges.take 800 := CONTINUE_spec

open unicode unicode.tables Spec.Rust in
theorem coverage.continue_end :
    intervals CONTINUE_END.val = xidContinueRanges.drop 800 := CONTINUE_END_spec

theorem coverage.xid_start : ∀ (code : U32),
    unicode.tables.xid_start code ⦃ r => r = Spec.Rust.xidStart code.val ⦄ :=
  @unicode.tables.xid_start_spec

theorem coverage.xid_continue : ∀ (code : U32),
    unicode.tables.xid_continue code ⦃ r => r = Spec.Rust.xidContinue code.val ⦄ :=
  @unicode.tables.xid_continue_spec

theorem coverage.unicode_step : ∀ (src : Slice U8) (pos : Usize) (first : Bool),
    word.unicode_step src pos first ⦃ r =>
      r.map (·.val) = Spec.Rust.xidStep (specSource src) pos.val first ⦄ :=
  @word.unicode_step_spec

theorem coverage.identifier_step : ∀ (src : Slice U8) (pos : Usize) (first : Bool),
    word.identifier_step src pos first ⦃ r =>
      r.map (·.val) = Spec.Rust.identifierStep (specSource src) pos.val first ⦄ :=
  @word.identifier_step_spec

theorem coverage.identifier_or_keyword_end_loop : ∀ (first : Bool) (src : Slice U8) (pos : Usize),
    word.identifier_or_keyword_end_loop first src pos ⦃ r =>
      r.val = Spec.Rust.identifierEnd (specSource src) pos.val first ⦄ :=
  @word.identifier_or_keyword_end_loop_spec

theorem coverage.identifier_or_keyword_end : ∀ (src : Slice U8) (pos : Usize),
    word.identifier_or_keyword_end src pos ⦃ r =>
      r.val = Spec.Rust.identifierOrKeywordEnd (specSource src) pos.val ⦄ :=
  @word.identifier_or_keyword_end_spec

theorem coverage.reserved_raw_name : ∀ (src : Slice U8),
    word.reserved_raw_name src ⦃ r => r = Spec.Rust.reservedRawName (specSource src) ⦄ :=
  @word.reserved_raw_name_spec

theorem coverage.raw_identifier : ∀ (src : Slice U8) (pos : Usize),
    word.raw_identifier src pos ⦃ r => word.specRaw r = Spec.Rust.rawIdentifier (specSource src) pos.val ⦄ :=
  @word.raw_identifier_spec

theorem coverage.raw_lifetime : ∀ (src : Slice U8) (pos : Usize),
    word.raw_lifetime src pos ⦃ r =>
      word.specRawLifetime r = Spec.Rust.rawLifetime (specSource src) pos.val ⦄ :=
  @word.raw_lifetime_spec

structure Correspondence where
  function : Lean.Name
  proofModule : Lean.Name
  witness : Lean.Name

structure Evidence where
  key : String
  spec : Lean.Name
  correspondence : Option Correspondence
  tests : List String

def identifierWords : List Evidence :=
  ["IDENTIFIER_OR_KEYWORD.1", "IDENTIFIER_OR_KEYWORD.g1.1", "IDENTIFIER_OR_KEYWORD.g1.2"].map
    fun key => ⟨key, ``Spec.Rust.identifierOrKeywordEnd,
      some ⟨``word.identifier_or_keyword_end, `Proofs.Rust.Identifier, ``coverage.identifier_or_keyword_end⟩,
      ["word::tests::maximal_identifier_or_keyword"]⟩

def rawWords : List Evidence :=
  (["RAW_IDENTIFIER.1", "RESERVED_RAW_IDENTIFIER.1"].map fun key =>
    ⟨key, ``Spec.Rust.rawIdentifier,
     some ⟨``word.raw_identifier, `Proofs.Rust.Raw, ``coverage.raw_identifier⟩,
     ["word::tests::reserved_only_at_word_end", "word::tests::raw_identifier_boundaries"]⟩) ++
  (List.range 5).map fun i =>
    ⟨s!"RESERVED_RAW_IDENTIFIER.g1.{i + 1}", ``Spec.Rust.reservedRawName,
     some ⟨``word.reserved_raw_name, `Proofs.Rust.Raw, ``coverage.reserved_raw_name⟩,
     ["word::tests::reserved_only_at_word_end"]⟩

def rawLifetimes : List Evidence :=
  (["RAW_LIFETIME.1", "RESERVED_RAW_LIFETIME.1", "RESERVED_RAW_LIFETIME.g2.1",
    "RESERVED_RAW_LIFETIME.g2.2"] ++
    (List.range 5).map (fun i => s!"RESERVED_RAW_LIFETIME.g1.{i + 1}")).map fun key =>
    ⟨key, ``Spec.Rust.rawLifetime,
     some ⟨``word.raw_lifetime, `Proofs.Rust.Lifetime, ``coverage.raw_lifetime⟩,
     ["word::tests::raw_lifetime_names", "word::tests::raw_lifetime_cut_and_quotes"]⟩

def delimiters : List Evidence :=
  ["PUNCTUATION.31", "PUNCTUATION.32", "PUNCTUATION.46", "PUNCTUATION.47",
   "PUNCTUATION.49", "PUNCTUATION.51"].map fun key =>
    ⟨key, ``Spec.Rust.delimiter,
     some ⟨``initial.delimiter, `Proofs.Rust.Initial, ``coverage.delimiter⟩,
     ["initial::tests::six_delimiters"]⟩

def lineComments : List Evidence :=
  ["COMMENT.1", "COMMENT.2", "COMMENT.3",
   "LINE_COMMENT.1", "LINE_COMMENT.2", "LINE_COMMENT.3", "LINE_COMMENT.g1.1", "LINE_COMMENT.g1.2",
   "INNER_LINE_DOC.1", "INNER_LINE_DOC.g1.1", "INNER_LINE_DOC.g1.2",
   "OUTER_LINE_DOC.1", "OUTER_LINE_DOC.g1.1", "OUTER_LINE_DOC.g1.2"].map fun key =>
    ⟨key, ``Spec.Rust.lineComment,
     some ⟨``line.line_comment, `Proofs.Rust.Line, ``coverage.line_comment⟩,
     ["line::tests::line_openers_and_empty_bodies", "line::tests::doc_cr_and_original_byte_ranges"]⟩

def blockComments : List Evidence :=
  ["COMMENT.4", "COMMENT.5", "COMMENT.6",
   "BLOCK_COMMENT.1", "BLOCK_COMMENT.g1.1", "BLOCK_COMMENT.g1.2",
   "INNER_BLOCK_DOC.1", "INNER_BLOCK_DOC.g1.1", "INNER_BLOCK_DOC.g1.2",
   "OUTER_BLOCK_DOC.1", "OUTER_BLOCK_DOC.g1.1", "OUTER_BLOCK_DOC.g2.1", "OUTER_BLOCK_DOC.g2.2",
   "BLOCK_CHAR.1", "BLOCK_CHAR.g2.1", "BLOCK_CHAR.g2.2"].map fun key =>
    ⟨key, ``Spec.Rust.blockComment,
     some ⟨``block.block_comment, `Proofs.Rust.Block, ``coverage.block_comment⟩,
     ["block::tests::block_openers_and_doc_styles", "block::tests::first_block_error",
      "block::tests::nested_and_overlapping_pairs"]⟩

def nestedBlocks : List Evidence :=
  ["BLOCK_COMMENT_OR_DOC.1", "BLOCK_COMMENT_OR_DOC.2", "BLOCK_COMMENT_OR_DOC.3"].map fun key =>
    ⟨key, ``Spec.Rust.blockEnd,
     some ⟨``block.block_end, `Proofs.Rust.Block, ``coverage.block_end⟩,
     ["block::tests::resume_after_each_nested_style", "block::tests::first_balanced_close"]⟩

def shebangRules : List Evidence :=
  ["SHEBANG.1", "SHEBANG.g2.1", "SHEBANG.g2.2", "SHEBANG.g2.3",
   "SHEBANG.g3.1", "SHEBANG.g3.2"].map fun key =>
    ⟨key, ``Spec.Rust.shebangEnd,
     some ⟨``shebang.shebang_end, `Proofs.Rust.Shebang, ``coverage.shebang_end⟩,
     ["shebang::tests::first_line_and_original_offsets", "shebang::tests::attribute_lookahead"]⟩

def evidence : List Evidence := [
  ⟨"helper.read_byte", ``Spec.Rust.readByte,
    some ⟨``input.read_byte, `Proofs.Rust.Input, ``coverage.read_byte⟩,
    ["input::tests::only_a_crlf_pair_changes_the_first_byte"]⟩,
  ⟨"helper.tail_byte", ``Spec.Rust.tailByte,
    some ⟨``input.utf8.tail_byte, `Proofs.Rust.Utf8, ``coverage.tail_byte⟩,
    ["input::utf8::tests::every_scalar_and_truncated_prefix"]⟩,
  ⟨"helper.continuation", ``Spec.Rust.continuation,
    some ⟨``input.utf8.continuation, `Proofs.Rust.Utf8, ``coverage.continuation⟩,
    ["input::utf8::tests::fourth_byte_and_unaligned_offsets"]⟩,
  ⟨"helper.second_allowed", ``Spec.Rust.secondAllowed,
    some ⟨``input.utf8.second_allowed, `Proofs.Rust.Utf8, ``coverage.second_allowed⟩,
    ["input::utf8::tests::malformed_leads_and_continuations"]⟩,
  ⟨"helper.decode_at", ``Spec.Rust.decodeAt,
    some ⟨``input.utf8.decode_at, `Proofs.Rust.Utf8, ``coverage.decode_at⟩,
    ["input::utf8::tests::every_scalar_and_truncated_prefix",
     "input::utf8::tests::malformed_leads_and_continuations",
     "input::utf8::tests::fourth_byte_and_unaligned_offsets"]⟩,
  ⟨"input.encoding.utf8", ``Spec.Rust.validateUtf8,
    some ⟨``input.utf8.validate_utf8, `Proofs.Rust.Validation, ``coverage.validate_utf8⟩,
    ["input::utf8::tests::validate_before_normalization_or_comments"]⟩,
  ⟨"input.encoding.invalid", ``Spec.Rust.validateFrom,
    some ⟨``input.utf8.validate_utf8_loop, `Proofs.Rust.Validation, ``coverage.validate_utf8_loop⟩,
    ["input::utf8::tests::first_invalid_byte_after_mixed_width_prefix",
     "input::utf8::tests::validate_before_normalization_or_comments"]⟩,
  ⟨"input.byte-order-mark", ``Spec.Rust.sourceStart,
    some ⟨``input.source_start, `Proofs.Rust.Source, ``coverage.source_start⟩,
    ["input::tests::validate_then_skip_only_the_initial_bom"]⟩,
  ⟨"input.shebang.removal", ``Spec.Rust.sourcePrefix,
    some ⟨``shebang.source_prefix, `Proofs.Rust.Shebang, ``coverage.source_prefix⟩,
    ["shebang::tests::first_line_and_original_offsets", "shebang::tests::attribute_lookahead"]⟩,
  ⟨"input.crlf", ``Spec.Rust.normalizedByte,
    some ⟨``input.normalized_byte, `Proofs.Rust.Input, ``coverage.normalized_byte⟩,
    ["input::tests::only_a_crlf_pair_changes_the_first_byte",
     "input::tests::normalization_is_single_pass_and_keeps_raw_offsets"]⟩,
  ⟨"CHAR.1", ``Spec.Rust.readCharacter,
    some ⟨``input.read_character, `Proofs.Rust.Character, ``coverage.read_character⟩,
    ["input::tests::normalized_scalars_keep_original_offsets"]⟩,
  ⟨"helper.whitespace_end_loop", ``Spec.Rust.whitespaceEnd,
    some ⟨``whitespace.whitespace_end_loop, `Proofs.Rust.Whitespace, ``coverage.whitespace_end_loop⟩,
    ["whitespace::tests::maximal_run_stops_at_nonspace_or_invalid_input"]⟩,
  ⟨"helper.whitespace_end", ``Spec.Rust.whitespaceEnd,
    some ⟨``whitespace.whitespace_end, `Proofs.Rust.Whitespace, ``coverage.whitespace_end⟩,
    ["whitespace::tests::maximal_run_stops_at_nonspace_or_invalid_input",
     "whitespace::tests::pattern_whitespace_over_every_scalar"]⟩,
  ⟨"helper.line_end_loop", ``Spec.Rust.lineEnd,
    some ⟨``line.line_end_loop, `Proofs.Rust.Line, ``coverage.line_end_loop⟩,
    ["line::tests::only_lf_and_crlf_end_lines", "line::tests::first_bare_cr_in_doc_content"]⟩,
  ⟨"LINE_DOC_COMMENT_CONTENT.1", ``Spec.Rust.lineEnd,
    some ⟨``line.line_end, `Proofs.Rust.Line, ``coverage.line_end⟩,
    ["line::tests::only_lf_and_crlf_end_lines", "line::tests::first_bare_cr_in_doc_content"]⟩,
  ⟨"helper.after_byte", ``Spec.Rust.afterByte,
    some ⟨``line.after_byte, `Proofs.Rust.Line, ``coverage.after_byte⟩,
    ["line::tests::line_openers_and_empty_bodies"]⟩,
  ⟨"helper.line_style", ``Spec.Rust.lineStyle,
    some ⟨``line.line_style, `Proofs.Rust.Line, ``coverage.line_style⟩,
    ["line::tests::line_openers_and_empty_bodies", "line::tests::doc_cr_and_original_byte_ranges"]⟩,
  ⟨"helper.first_bare_cr_loop", ``Spec.Rust.firstBareCr,
    some ⟨``line.first_bare_cr_loop, `Proofs.Rust.Line, ``coverage.first_bare_cr_loop⟩,
    ["line::tests::bounded_bare_cr_uses_file_normalization"]⟩,
  ⟨"helper.first_bare_cr", ``Spec.Rust.firstBareCr,
    some ⟨``line.first_bare_cr, `Proofs.Rust.Line, ``coverage.first_bare_cr⟩,
    ["line::tests::bounded_bare_cr_uses_file_normalization"]⟩,
  ⟨"helper.after_pair", ``Spec.Rust.afterPair,
    some ⟨``block.after_pair, `Proofs.Rust.Block, ``coverage.after_pair⟩,
    ["block::tests::nested_and_overlapping_pairs"]⟩,
  ⟨"helper.block_end_loop", ``Spec.Rust.blockEnd,
    some ⟨``block.block_end_loop, `Proofs.Rust.Block, ``coverage.block_end_loop⟩,
    ["block::tests::first_balanced_close"]⟩,
  ⟨"helper.block_end", ``Spec.Rust.blockEnd,
    some ⟨``block.block_end, `Proofs.Rust.Block, ``coverage.block_end⟩,
    ["block::tests::first_balanced_close", "block::tests::nested_and_overlapping_pairs"]⟩,
  ⟨"helper.block_style", ``Spec.Rust.blockStyle,
    some ⟨``block.block_style, `Proofs.Rust.Block, ``coverage.block_style⟩,
    ["block::tests::block_openers_and_doc_styles", "block::tests::first_block_error"]⟩,
  ⟨"helper.scan_trivia", ``Spec.Rust.triviaToken,
    some ⟨``trivia.scan_trivia, `Proofs.Rust.Trivia, ``coverage.scan_trivia⟩,
    ["trivia::tests::individual_trivia_ranges", "trivia::tests::committed_trivia_errors"]⟩,
  ⟨"helper.trivia_step", ``Spec.Rust.triviaStep,
    some ⟨``trivia.trivia_step, `Proofs.Rust.Trivia, ``coverage.trivia_step⟩,
    ["trivia::tests::ordinary_comments_across_lines"]⟩,
  ⟨"helper.trivia_end_loop", ``Spec.Rust.triviaEnd,
    some ⟨``trivia.trivia_end_loop, `Proofs.Rust.Trivia, ``coverage.trivia_end_loop⟩,
    ["trivia::tests::ordinary_comments_across_lines", "trivia::tests::stop_before_documentation_or_error"]⟩,
  ⟨"helper.trivia_end", ``Spec.Rust.triviaEnd,
    some ⟨``trivia.trivia_end, `Proofs.Rust.Trivia, ``coverage.trivia_end⟩,
    ["trivia::tests::ordinary_comments_across_lines", "trivia::tests::stop_before_documentation_or_error"]⟩,
  ⟨"helper.pack_token", ``Spec.Rust.packToken,
    some ⟨``token.pack_token, `Proofs.Rust.Token, ``coverage.pack_token⟩,
    ["token::tests::compact_offsets", "token::tests::original_ranges_from_ends"]⟩,
  ⟨"helper.token_span", ``Spec.Rust.tokenSpan,
    some ⟨``token.token_span, `Proofs.Rust.Token, ``coverage.token_span⟩,
    ["token::tests::original_ranges_from_ends"]⟩,
  ⟨"helper.ascii_word_byte", ``Spec.Rust.asciiWordByte,
    some ⟨``word.ascii_word_byte, `Proofs.Rust.Word, ``coverage.ascii_word_byte⟩,
    ["word::tests::every_ascii_word_pair"]⟩,
  ⟨"helper.ascii_word_end_loop", ``Spec.Rust.asciiWordEnd,
    some ⟨``word.ascii_word_end_loop, `Proofs.Rust.Word, ``coverage.ascii_word_end_loop⟩,
    ["word::tests::every_ascii_word_pair", "word::tests::ascii_word_boundaries"]⟩,
  ⟨"helper.ascii_word_end", ``Spec.Rust.asciiWordEnd,
    some ⟨``word.ascii_word_end, `Proofs.Rust.Word, ``coverage.ascii_word_end⟩,
    ["word::tests::every_ascii_word_pair", "word::tests::ascii_word_boundaries"]⟩,
  ⟨"helper.scan_initial", ``Spec.Rust.scanInitial,
    some ⟨``initial.scan_initial, `Proofs.Rust.Initial, ``coverage.scan_initial⟩,
    ["initial::tests::six_delimiters", "initial::tests::function_tokens_through_eof",
     "initial::tests::misses_and_comment_errors"]⟩,
  ⟨"helper.stream_token", ``Spec.Rust.streamToken,
    some ⟨``stream.stream_token, `Proofs.Rust.Collect, ``coverage.stream_token⟩,
    ["stream::tests::lossless_function_and_all_smaller_budgets",
     "stream::tests::validation_and_first_failure"]⟩,
  ⟨"helper.tokenize_initial_loop", ``Spec.Rust.streamFrom,
    some ⟨``stream.tokenize_initial_loop, `Proofs.Rust.Collect, ``coverage.tokenize_initial_loop⟩,
    ["stream::tests::lossless_function_and_all_smaller_budgets",
     "stream::tests::eof_and_long_streams"]⟩,
  ⟨"helper.tokenize_initial", ``Spec.Rust.tokenizeInitial,
    some ⟨``stream.tokenize_initial, `Proofs.Rust.Collect, ``coverage.tokenize_initial⟩,
    ["stream::tests::lossless_function_and_all_smaller_budgets",
     "stream::tests::validation_and_first_failure", "stream::tests::eof_and_long_streams"]⟩,
  ⟨"helper.significant", ``Spec.Rust.significant,
    some ⟨``cursor.significant, `Proofs.Rust.Cursor, ``coverage.significant⟩,
    ["cursor::tests::document_markers_and_delimiters_stay_visible"]⟩,
  ⟨"helper.next_significant_loop", ``Spec.Rust.nextSignificant,
    some ⟨``cursor.next_significant_loop, `Proofs.Rust.Cursor, ``coverage.next_significant_loop⟩,
    ["cursor::tests::document_markers_and_delimiters_stay_visible",
     "cursor::tests::empty_exhausted_and_past_end"]⟩,
  ⟨"helper.next_significant", ``Spec.Rust.nextSignificant,
    some ⟨``cursor.next_significant, `Proofs.Rust.Cursor, ``coverage.next_significant⟩,
    ["cursor::tests::document_markers_and_delimiters_stay_visible",
     "cursor::tests::empty_exhausted_and_past_end"]⟩,
  ⟨"helper.byte_index", ``Spec.Rust.byteIndex,
    some ⟨``spelling.byte_index, `Proofs.Rust.Spelling, ``coverage.byte_index⟩,
    ["spelling::tests::every_byte_of_an_offset"]⟩,
  ⟨"helper.equal_bytes", ``Spec.Rust.equalBytes,
    some ⟨``Slice.Insts.CoreCmpPartialEqSlice, `Proofs.Rust.Spelling, ``coverage.equal_bytes⟩,
    ["spelling::tests::exact_original_range"]⟩,
  ⟨"helper.spells", ``Spec.Rust.spells,
    some ⟨``spelling.spells, `Proofs.Rust.Spelling, ``coverage.spells⟩,
    ["spelling::tests::exact_original_range"]⟩,
  ⟨"helper.accepts_initial", ``Spec.Rust.Initial.accepts,
    some ⟨``terminal.accepts_initial, `Proofs.Rust.Terminal, ``coverage.accepts_initial⟩,
    ["terminal::tests::consume_one_visible_token", "terminal::tests::wrong_spelling_kind_or_stream"]⟩,
  ⟨"helper.demand_initial", ``Spec.Rust.Initial.demand,
    some ⟨``terminal.demand_initial, `Proofs.Rust.Terminal, ``coverage.demand_initial⟩,
    ["terminal::tests::consume_one_visible_token", "terminal::tests::wrong_spelling_kind_or_stream"]⟩,
  ⟨"helper.initial_function_span", ``Spec.Rust.Initial.Function.span,
    some ⟨``parser.InitialFunction.span, `Proofs.Rust.Parser, ``coverage.initial_function_span⟩,
    ["parser::tests::function_tree_retains_original_bytes"]⟩,
  ⟨"helper.initial_file_span", ``Spec.Rust.Initial.File.span,
    some ⟨``parser.InitialFile.span, `Proofs.Rust.Parser, ``coverage.initial_file_span⟩,
    ["parser::tests::function_tree_retains_original_bytes"]⟩,
  ⟨"helper.parse_initial", ``Spec.Rust.Initial.parseInitial,
    some ⟨``parser.parse_initial, `Proofs.Rust.Parser, ``coverage.parse_initial⟩,
    ["parser::tests::function_tree_retains_original_bytes",
     "parser::tests::first_mismatch_in_the_initial_grammar",
     "parser::tests::collection_precedes_grammar"]⟩,
  ⟨"helper.in_ranges_loop", ``Spec.Rust.inRanges,
    some ⟨``unicode.in_ranges_loop, `Proofs.Rust.Unicode, ``coverage.in_ranges_loop⟩,
    ["unicode::tests::closed_ranges_and_gaps"]⟩,
  ⟨"helper.in_ranges", ``Spec.Rust.inRanges,
    some ⟨``unicode.in_ranges, `Proofs.Rust.Unicode, ``coverage.in_ranges⟩,
    ["unicode::tests::closed_ranges_and_gaps"]⟩,
  ⟨"helper.start_pages", ``Spec.Rust.xidStartRanges,
    some ⟨``unicode.tables.START, `Proofs.Rust.Unicode, ``coverage.start_pages⟩,
    ["unicode::tests::unicode_properties"]⟩,
  ⟨"helper.start_end", ``Spec.Rust.xidStartRanges,
    some ⟨``unicode.tables.START_END, `Proofs.Rust.Unicode, ``coverage.start_end⟩,
    ["unicode::tests::unicode_properties"]⟩,
  ⟨"helper.continue_pages", ``Spec.Rust.xidContinueRanges,
    some ⟨``unicode.tables.CONTINUE, `Proofs.Rust.Unicode, ``coverage.continue_pages⟩,
    ["unicode::tests::unicode_properties"]⟩,
  ⟨"helper.continue_end", ``Spec.Rust.xidContinueRanges,
    some ⟨``unicode.tables.CONTINUE_END, `Proofs.Rust.Unicode, ``coverage.continue_end⟩,
    ["unicode::tests::unicode_properties"]⟩,
  ⟨"XID_Start.1", ``Spec.Rust.xidStart,
    some ⟨``unicode.tables.xid_start, `Proofs.Rust.Unicode, ``coverage.xid_start⟩,
    ["unicode::tests::unicode_properties"]⟩,
  ⟨"XID_Continue.1", ``Spec.Rust.xidContinue,
    some ⟨``unicode.tables.xid_continue, `Proofs.Rust.Unicode, ``coverage.xid_continue⟩,
    ["unicode::tests::unicode_properties"]⟩,
  ⟨"helper.unicode_step", ``Spec.Rust.xidStep,
    some ⟨``word.unicode_step, `Proofs.Rust.Identifier, ``coverage.unicode_step⟩,
    ["word::tests::identifier_positions_for_every_scalar"]⟩,
  ⟨"helper.identifier_step", ``Spec.Rust.identifierStep,
    some ⟨``word.identifier_step, `Proofs.Rust.Identifier, ``coverage.identifier_step⟩,
    ["word::tests::identifier_positions_for_every_scalar"]⟩,
  ⟨"helper.identifier_or_keyword_end_loop", ``Spec.Rust.identifierEnd,
    some ⟨``word.identifier_or_keyword_end_loop, `Proofs.Rust.Identifier,
      ``coverage.identifier_or_keyword_end_loop⟩, ["word::tests::maximal_identifier_or_keyword"]⟩
] ++ identifierWords ++ rawWords ++ rawLifetimes ++ delimiters ++ lineComments ++ blockComments ++
  nestedBlocks ++ shebangRules ++
  (List.range 11).map fun i =>
  ⟨s!"WHITESPACE.{i + 1}", ``Spec.Rust.whitespace,
    some ⟨``whitespace.whitespace, `Proofs.Rust.Whitespace, ``coverage.whitespace⟩,
    ["whitespace::tests::pattern_whitespace_over_every_scalar"]⟩

open Lean in
run_cmd do
  let env ← getEnv
  let checkModule (decl expected : Name) : Elab.Command.CommandElabM Unit := do
    let some i := env.getModuleIdxFor? decl | throwError "Missing import for {decl}"
    unless env.header.moduleNames[i]! == expected do
      throwError "Expected {decl} in {expected}"
  let mut implemented : NameSet := {}
  for entry in evidence do
    let some i := env.getModuleIdxFor? entry.spec | throwError "Missing spec for {entry.key}"
    unless (`Spec.Rust).isPrefixOf env.header.moduleNames[i]! do
      throwError "Expected {entry.spec} in the Rust specification"
    let .defnInfo _ ← getConstInfo entry.spec | throwError "Expected a definition for {entry.spec}"
    let some ⟨fn, proofModule, witness⟩ := entry.correspondence | continue
    implemented := implemented.insert fn
    let proof := fn.appendAfter "_spec"
    checkModule fn `SeedbedRust.Funs
    checkModule proof proofModule
    let .defnInfo d ← getConstInfo fn | throwError "Expected a definition for {fn}"
    unless d.safety == .safe do throwError "Expected a safe definition for {fn}"
    if let some (.defnInfo aux) := env.find? (Compiler.mkUnsafeRecName fn) then
      unless aux.safety == .partial && aux.type.eqv d.type do
        throwError "Unexpected recursion implementation for {fn}"
      implemented := implemented.insert aux.name
    if let some info := Elab.PartialFixpoint.eqnInfoExt.find? env fn then
      if let some eqn := info.fixEq? then
        let packed := info.declNameNonRec
        unless (d.value.find? (·.isConstOf packed)).isSome do
          throwError "Expected {fn} to use its packed recursion definition"
        let .thmInfo fixEq ← getConstInfo eqn | throwError "Missing equation for {packed}"
        for aux in [packed, packed ++ `_functional] do
          checkModule aux `SeedbedRust.Funs
          let .defnInfo a ← getConstInfo aux | throwError "Expected definition for {aux}"
          unless a.safety == .safe && (fixEq.type.find? (·.isConstOf aux)).isSome do
            throwError "Unexpected recursion definition {aux}"
          implemented := implemented.insert aux
    let .thmInfo p ← getConstInfo proof | throwError "Expected a theorem for {proof}"
    let .thmInfo w ← getConstInfo witness | throwError "Expected a theorem for {witness}"
    for decl in [fn, entry.spec] do
      unless (p.type.find? (·.isConstOf decl)).isSome do
        throwError "{proof} must relate {fn} to {entry.spec}"
    unless w.type.consumeMData.eqv p.type.consumeMData && w.value.consumeMData.isConstOf proof do
      throwError "Incorrect witness for {proof}"
    for dep in ← collectAxioms witness do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected assumption {dep} in {witness}"
  let some idx := env.getModuleIdx? `SeedbedRust.Funs | throwError "Missing translation"
  let ownedMatcher := fun n => Meta.isMatcherCore env n && implemented.contains n.getPrefix
  for info in env.header.moduleData[idx]!.constants do
    if let .defnInfo d := info then
      if implemented.contains d.name || ownedMatcher d.name then continue
      if isPrivateName d.name && d.safety == .safe then
        if let .str matcher "splitter" := privateToUserName d.name then
          if ownedMatcher matcher then continue
      throwError "Missing Rust evidence for {d.name}"

end seedbed_rust
