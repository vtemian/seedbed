import Proofs.PHP.Casts
import Proofs.PHP.Comments
import Proofs.PHP.Embedding
import Proofs.PHP.Keyword
import Proofs.PHP.Lookahead
import Proofs.PHP.Names
import Proofs.PHP.Projection
import Proofs.PHP.Punctuation
import Proofs.PHP.ReadWord
import Proofs.PHP.Visibility
import Proofs.PHP.Words
import Spec.PHP.Full.Casts
import Spec.PHP.Full.Examples
import Spec.PHP.Full.Gap
import Spec.PHP.Full.Longest
import Spec.PHP.Full.Whole
open Aeneas Aeneas.Std Result

namespace seedbed_php

theorem coverage.form : ∀ text : Slice U8,
    cast.form text ⦃ r => r.map cast.specForm = Spec.PHP.Full.Cast.lookup (specSource text) ⦄ :=
  @cast.form_spec

theorem coverage.read_cast : ∀ (src : Slice U8) (pos : Usize),
    cast.read_cast src pos ⦃ r =>
      r.map cast.specCast = Spec.PHP.Full.Cast.read ((specSource src).drop pos.val) pos.val ⦄ :=
  @cast.read_cast_spec

theorem coverage.initial : lookahead.initial ⦃ r => lookahead.specStates r = Spec.PHP.Full.Gap.initial ⦄ :=
  @lookahead.initial_spec

theorem coverage.live : ∀ q : lookahead.States,
    lookahead.live q ⦃ r => r = Spec.PHP.Full.Gap.live (lookahead.specStates q) ⦄ :=
  @lookahead.live_spec

theorem coverage.advance : ∀ (q : lookahead.States) (b : U8),
    lookahead.advance q b ⦃ r =>
      lookahead.specStates r = Spec.PHP.Full.Gap.advance (lookahead.specStates q) b.val ⦄ :=
  @lookahead.advance_spec

theorem coverage.variable_follows : ∀ (src : Slice U8) (pos : Usize),
    lookahead.variable_follows src pos ⦃ r =>
      r = Spec.PHP.Full.Lookahead.follows .amp ((specSource src).drop pos.val) ⦄ :=
  @lookahead.variable_follows_spec

theorem coverage.after_ampersand : ∀ (src : Slice U8) (pos : Usize),
    lookahead.after_ampersand src pos ⦃ r =>
      (r.val, pos.val) = Spec.PHP.Full.Lookahead.read .amp pos.val ((specSource src).drop pos.val) ⦄ :=
  @lookahead.after_ampersand_spec

theorem coverage.word_follows : ∀ (src : Slice U8) (pos : Usize) (fromWord : Bool),
    lookahead.word_follows src pos fromWord ⦃ r =>
      r = Spec.PHP.Full.Lookahead.follows (if fromWord then .fromWord else .enumName)
        ((specSource src).drop pos.val) ⦄ :=
  @lookahead.word_follows_spec

theorem coverage.last_word : ∀ (src : Slice U8) (pos : Usize) (fromWord : Bool),
    lookahead.last_word src pos fromWord ⦃ r =>
      r.map (·.val) = Spec.PHP.Full.Lookahead.find (if fromWord then .fromWord else .enumName)
        pos.val ((specSource src).drop pos.val) ⦄ :=
  @lookahead.last_word_spec

theorem coverage.after_yield : ∀ (src : Slice U8) (pos : Usize),
    lookahead.after_yield src pos ⦃ r =>
      (r.1.val, r.2.val) = Spec.PHP.Full.Lookahead.read .fromWord pos.val ((specSource src).drop pos.val) ⦄ :=
  @lookahead.after_yield_spec

theorem coverage.after_enum : ∀ (src : Slice U8) (pos : Usize),
    lookahead.after_enum src pos ⦃ r =>
      (r.val, pos.val) = Spec.PHP.Full.Lookahead.read .enumName pos.val ((specSource src).drop pos.val) ⦄ :=
  @lookahead.after_enum_spec

theorem coverage.lower : ∀ b : U8,
    keyword.lower b ⦃ r => r.val = Spec.PHP.Full.Keyword.lower b.val ⦄ :=
  @keyword.lower_spec

theorem coverage.starts_word : ∀ (src : Slice U8) (pos : Usize) (word : Slice U8),
    keyword.starts_word src pos word ⦃ r =>
      r = Spec.PHP.Full.Lookahead.starts ((specSource src).drop pos.val) (specSource word) ⦄ :=
  @keyword.starts_word_spec

theorem coverage.after_visibility : ∀ (src : Slice U8) (pos : Usize) (kind : U16),
    keyword.after_visibility src pos kind ⦃ r =>
      (r.1.val, r.2.val) = Spec.PHP.Full.Visibility.read kind.val pos.val ((specSource src).drop pos.val) ⦄ :=
  @keyword.after_visibility_spec

theorem coverage.pack : ∀ src : Slice U8, src.length ≤ 15 →
    keyword.pack src ⦃ r => r.val = Spec.PHP.Full.Keyword.pack ((specSource src).map Spec.PHP.Full.Keyword.lower) ⦄ :=
  @keyword.pack_spec

theorem coverage.lookup : ∀ (table : Slice (U128 × U16)) (key : U128), keyword.Valid (keyword.rows table.val) →
    keyword.lookup table key ⦃ r => r.val = (Spec.PHP.Full.Keyword.byKey key.val).getD 262 ⦄ :=
  @keyword.lookup_spec

theorem coverage.keyword_candidate : ∀ src : Slice U8,
    keyword.keyword_candidate src ⦃ r => r.val = Spec.PHP.Full.Keyword.candidate (specSource src) ⦄ :=
  @keyword.keyword_candidate_spec

theorem coverage.link : ∀ (src : Slice U8) (pos : Usize),
    name.link src pos ⦃ r => r.map (·.val) = Spec.PHP.Full.Name.link (specSource src) pos.val ⦄ :=
  @name.link_spec

theorem coverage.name_tail : ∀ (src : Slice U8) (pos : Usize),
    name.tail_end src pos ⦃ r => r.val = Spec.PHP.Full.Name.tailEnd (specSource src) pos.val ⦄ :=
  @name.tail_end_spec

theorem coverage.relative : ∀ (src : Slice U8) (pos first : Usize), pos.val ≤ first.val →
    first.val ≤ src.length →
    name.relative src pos first ⦃ r => r = Spec.PHP.Full.Name.relative (specSource src) pos.val first.val ⦄ :=
  @name.relative_spec

theorem coverage.read_name : ∀ (src : Slice U8) (pos : Usize),
    name.read_name src pos ⦃ r => r.map name.specName = Spec.PHP.Full.Name.read (specSource src) pos.val ⦄ :=
  @name.read_name_spec

theorem coverage.word_finish : ∀ (src : Slice U8) (pos : Usize) (kind : U16),
    word.finish src pos kind ⦃ r =>
      (r.1.val, r.2.val) = Spec.PHP.Full.Word.finish kind.val pos.val ((specSource src).drop pos.val) ⦄ :=
  @word.finish_spec

theorem coverage.classify : ∀ (src : Slice U8) (pos : Usize) (n : name.Name),
    pos.val < n.stop.val → n.stop.val ≤ src.length →
    word.classify src pos n ⦃ r =>
      (r.1.val, r.2.val) = Spec.PHP.Full.Word.classify (specSource src) pos.val (name.specName n) ⦄ :=
  @word.classify_spec

theorem coverage.read_word : ∀ (src : Slice U8) (pos : Usize) (property : Bool),
    word.read_word src pos property ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = Spec.PHP.Full.Word.read (specSource src) pos.val property ⦄ :=
  @word.read_word_spec

theorem coverage.label_byte : ∀ (b : U8) (digits : Bool),
    label.label_byte b digits ⦃ r =>
      r = if digits then Spec.PHP.Full.Label.part b.val else Spec.PHP.Full.Label.start b.val ⦄ :=
  @label.label_byte_spec

theorem coverage.label_tail : ∀ (src : Slice U8) (pos : Usize),
    label.tail_end src pos ⦃ r => r.val = Spec.PHP.Full.Label.tailEnd (specSource src) pos.val ⦄ :=
  @label.tail_end_spec

theorem coverage.label_end : ∀ (src : Slice U8) (pos : Usize),
    label.label_end src pos ⦃ r => r.map (·.val) = Spec.PHP.Full.Label.read ((specSource src).drop pos.val) pos.val ⦄ :=
  @label.label_end_spec

theorem coverage.variable_end : ∀ (src : Slice U8) (pos : Usize),
    label.variable_end src pos ⦃ r =>
      r.map (·.val) = Spec.PHP.Full.Label.readVariable ((specSource src).drop pos.val) pos.val ⦄ :=
  @label.variable_end_spec

theorem coverage.marker : ∀ (src : Slice U8) (pos : Usize) (mode : Bool),
    comment.marker src pos mode ⦃ r => r = Spec.PHP.Full.Comment.marker mode ((specSource src).drop pos.val) ⦄ :=
  @comment.marker_spec

theorem coverage.comment_boundary : ∀ (src : Slice U8) (pos : Usize) (mode : Bool),
    comment.boundary src pos mode ⦃ r => r.val = Spec.PHP.Full.Comment.boundary mode (specSource src) pos.val ⦄ :=
  @comment.boundary_spec

theorem coverage.block : ∀ (src : Slice U8) (pos : Usize),
    comment.block src pos ⦃ r => comment.specComment r =
      Spec.PHP.Full.Comment.multi ((specSource src).drop pos.val) pos.val ⦄ :=
  @comment.block_spec

theorem coverage.read_comment : ∀ (src : Slice U8) (pos : Usize) (property : Bool),
    comment.read_comment src pos property ⦃ r => r.map comment.specComment =
      Spec.PHP.Full.Comment.read ((specSource src).drop pos.val) pos.val property ⦄ :=
  @comment.read_comment_spec

theorem coverage.branch : ∀ a b : U8,
    punctuation.branch a b ⦃ r => punctuation.specBranch r =
      Spec.PHP.Full.Punctuation.find punctuation.table a.val b.val ⦄ :=
  @punctuation.branch_spec

theorem coverage.compound : ∀ (src : Slice U8) (pos : Usize),
    punctuation.compound src pos ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      (Spec.PHP.Full.Punctuation.compound ((specSource src).drop pos.val)).map (fun p => (p.1, pos.val + p.2)) ⦄ :=
  @punctuation.compound_spec

theorem coverage.read_punctuation : ∀ (src : Slice U8) (pos : Usize),
    punctuation.read_punctuation src pos ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.PHP.Full.Punctuation.read ((specSource src).drop pos.val) pos.val ⦄ :=
  @punctuation.read_punctuation_spec

theorem coverage.project_kind : ∀ kind : U16,
    project_kind kind ⦃ r => r.map (·.val) = Spec.PHP.Full.projectKind kind.val ⦄ :=
  @project_kind_spec

theorem coverage.read_byte : ∀ (source : Slice U8) (pos : Usize),
    read_byte source pos ⦃ r => r.map (·.val) = Spec.PHP.readByte (specSource source) pos.val ⦄ :=
  @read_byte_spec

theorem coverage.byte_is : ∀ (src : Slice U8) (pos offset : Usize) (byte : U8),
    tags.byte_is src pos offset byte ⦃ r =>
      r = Spec.PHP.byteIs ((specSource src).drop pos.val) offset.val byte.val ⦄ :=
  @tags.byte_is_spec

theorem coverage.newline_width : ∀ (src : Slice U8) (pos : Usize),
    tags.newline_width src pos ⦃ r => r.val = Spec.PHP.newline ((specSource src).drop pos.val) ⦄ :=
  @tags.newline_width_spec

theorem coverage.closing_width : ∀ (src : Slice U8) (pos : Usize),
    tags.closing_width src pos ⦃ r =>
      r.map (·.val) = Spec.PHP.closing ((specSource src).drop pos.val) ⦄ :=
  @tags.closing_width_spec

theorem coverage.php_word : ∀ (src : Slice U8) (pos : Usize),
    tags.php_word src pos ⦃ r => r = Spec.PHP.phpWord ((specSource src).drop pos.val) ⦄ :=
  @tags.php_word_spec

theorem coverage.tag_gap : ∀ (src : Slice U8) (pos : Usize),
    tags.tag_gap src pos ⦃ r => r.map (·.val) = Spec.PHP.tagGap ((specSource src).drop pos.val) ⦄ :=
  @tags.tag_gap_spec

theorem coverage.opening : ∀ (src : Slice U8) (pos : Usize),
    tags.opening src pos ⦃ r => r.map (fun p => (tags.specOpening p.1, p.2.val)) =
      Spec.PHP.opening ((specSource src).drop pos.val) ⦄ :=
  @tags.opening_spec

theorem coverage.html_end : ∀ (src : Slice U8) (pos : Usize),
    tags.html_end src pos ⦃ r => r.val = Spec.PHP.htmlEnd (specSource src) pos.val ⦄ :=
  @tags.html_end_spec

theorem coverage.space : ∀ (b : U8),
    whitespace.space b ⦃ r => r = Spec.PHP.space b.val ⦄ :=
  @whitespace.space_spec

theorem coverage.whitespace_end : ∀ (src : Slice U8) (pos : Usize),
    whitespace.whitespace_end src pos ⦃ r => r.val = Spec.PHP.whitespaceEnd (specSource src) pos.val ⦄ :=
  @whitespace.whitespace_end_spec

theorem coverage.blanks_end : ∀ (src : Slice U8) (pos : Usize),
    whitespace.blanks_end src pos ⦃ r => r.val = Spec.PHP.blanksEnd (specSource src) pos.val ⦄ :=
  @whitespace.blanks_end_spec

theorem coverage.boundary : ∀ (src : Slice U8) (pos : Usize),
    initial.boundary src pos ⦃ r => r = Spec.PHP.Initial.boundary ((specSource src).drop pos.val) ⦄ :=
  @initial.boundary_spec

theorem coverage.letter : ∀ (b lower : U8),
    initial.letter b lower ⦃ r => r = decide (b.val ||| 32 = lower.val) ⦄ :=
  @initial.letter_spec

theorem coverage.echo_word : ∀ (src : Slice U8) (pos : Usize),
    initial.echo_word src pos ⦃ r => r = Spec.PHP.Initial.echoWord ((specSource src).drop pos.val) ⦄ :=
  @initial.echo_word_spec

theorem coverage.echo_keyword : ∀ (src : Slice U8) (pos : Usize),
    initial.echo_keyword src pos ⦃ r => r = Spec.PHP.Initial.echoKeyword ((specSource src).drop pos.val) ⦄ :=
  @initial.echo_keyword_spec

theorem coverage.next_outside : ∀ (src : Slice U8) (pos : Usize),
    initial.next_outside src pos ⦃ r => initial.specToken pos.val r =
      Spec.PHP.Initial.nextOutside ((specSource src).drop pos.val) pos.val ⦄ :=
  @initial.next_outside_spec

theorem coverage.paired : ∀ (src : Slice U8) (pos : Usize) (b : U8),
    initial.paired src pos b ⦃ r => r = Spec.PHP.Initial.paired b.val ((specSource src).drop pos.val) ⦄ :=
  @initial.paired_spec

theorem coverage.digit : ∀ b : U8,
    initial.digit b ⦃ r => r = Spec.PHP.Initial.digit b.val ⦄ :=
  @initial.digit_spec

theorem coverage.next_inside : ∀ (src : Slice U8) (pos : Usize),
    initial.next_inside src pos ⦃ r => r.map (initial.specToken pos.val) =
      Spec.PHP.Initial.nextInside ((specSource src).drop pos.val) pos.val ⦄ :=
  @initial.next_inside_spec

theorem coverage.next_token : ∀ (src : Slice U8) (pos : Usize) (script : Bool),
    initial.next_token src pos script ⦃ r => r.map (initial.specToken pos.val) =
      Spec.PHP.Initial.nextToken ((specSource src).drop pos.val) pos.val script ⦄ :=
  @initial.next_token_spec

theorem coverage.script_after : ∀ (k : initial.Kind),
    initial.script_after k ⦃ r => r = Spec.PHP.Initial.scriptAfter (initial.specKind k) ⦄ :=
  @initial.script_after_spec

theorem coverage.scan : ∀ src : Slice U8,
    initial.scan src ⦃ r => r.map initial.specTokens = Spec.PHP.Initial.scan (specSource src) 0 false ⦄ :=
  @initial.scan_spec

open initial.parser in
theorem coverage.single : ∀ (start stop : Usize),
    single start stop ⦃ r => r = decide (stop.val = start.val + 1) ⦄ :=
  @single_spec

open initial.parser in
theorem coverage.after_value : ∀ (plus : Option Usize) (start : Usize) (t : initial.Token),
    after_value plus start t ⦃ r => specTransition r =
      Spec.PHP.Initial.transition (.value (plus.map (·.val))) (initial.specToken start.val t) ⦄ :=
  @after_value_spec

open initial.parser in
theorem coverage.transition : ∀ (m : Mode) (start : Usize) (t : initial.Token),
    transition m start t ⦃ r => specTransition r =
      Spec.PHP.Initial.transition (specMode m) (initial.specToken start.val t) ⦄ :=
  @transition_spec

open initial.parser in
theorem coverage.terminal : ∀ (raw : initial.Token) (pos : Nat),
    terminal raw ⦃ r => r.map (initial.specToken pos) = Spec.PHP.Initial.terminal (initial.specToken pos raw) ⦄ :=
  @terminal_spec

open initial.parser in
theorem coverage.append : ∀ (rs : alloc.vec.Vec Row) (emit : Emit),
    rs.val.length + (specEmit emit).length ≤ Usize.max →
    append rs emit ⦃ r => specRows r = specRows rs ++ specEmit emit ⦄ :=
  @append_spec

open initial.parser in
theorem coverage.finish : ∀ (rows : alloc.vec.Vec Row) (m : Mode) (pos : Usize),
    finish rows m pos ⦃ r => specResult r =
      if specMode m = .top then .ok (specRows rows)
      else .error (.unexpected (specMode m).expected (Spec.PHP.Initial.eof pos.val)) ⦄ :=
  @finish_spec

open initial.parser in
theorem coverage.parse_tokens : ∀ ts : Slice initial.Token,
    parse_tokens ts ⦃ r => specResult r =
      (runTokens ⟨[], .top⟩ 0 ts.val).map Spec.PHP.Initial.encode ⦄ :=
  @parse_tokens_spec

open initial.parser in
theorem coverage.parse : ∀ src : Slice U8,
    parse src ⦃ r => specFile r = (Spec.PHP.Initial.parse (specSource src)).map Spec.PHP.Initial.encode ⦄ :=
  @parse_spec

open Lean in
run_cmd do
  let env ← getEnv
  let checkModule (decl expected : Name) : Elab.Command.CommandElabM Unit := do
    let some i := env.getModuleIdxFor? decl | throwError "Missing import for {decl}"
    unless env.header.moduleNames[i]! == expected do
      throwError "Expected {decl} in {expected}"
  let checkProof (decl : Name) : Elab.Command.CommandElabM Unit := do
    let .thmInfo _ ← getConstInfo decl | throwError "Expected a theorem for {decl}"
    for dep in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected assumption {dep} in {decl}"
  for (fn, witness, origin) in [
      (``cast.form, ``coverage.form, `Proofs.PHP.Casts),
      (``cast.read_cast, ``coverage.read_cast, `Proofs.PHP.Casts),
      (``lookahead.initial, ``coverage.initial, `Proofs.PHP.Lookahead),
      (``lookahead.live, ``coverage.live, `Proofs.PHP.Lookahead),
      (``lookahead.advance, ``coverage.advance, `Proofs.PHP.Lookahead),
      (``lookahead.variable_follows, ``coverage.variable_follows, `Proofs.PHP.Lookahead),
      (``lookahead.after_ampersand, ``coverage.after_ampersand, `Proofs.PHP.Lookahead),
      (``lookahead.word_follows, ``coverage.word_follows, `Proofs.PHP.Words),
      (``lookahead.last_word, ``coverage.last_word, `Proofs.PHP.Words),
      (``lookahead.after_yield, ``coverage.after_yield, `Proofs.PHP.Words),
      (``lookahead.after_enum, ``coverage.after_enum, `Proofs.PHP.Words),
      (``keyword.lower, ``coverage.lower, `Proofs.PHP.Keyword),
      (``keyword.starts_word, ``coverage.starts_word, `Proofs.PHP.Visibility),
      (``keyword.after_visibility, ``coverage.after_visibility, `Proofs.PHP.Visibility),
      (``keyword.pack, ``coverage.pack, `Proofs.PHP.Keyword),
      (``keyword.lookup, ``coverage.lookup, `Proofs.PHP.Keyword),
      (``keyword.keyword_candidate, ``coverage.keyword_candidate, `Proofs.PHP.Keyword),
      (``name.link, ``coverage.link, `Proofs.PHP.Names),
      (``name.tail_end, ``coverage.name_tail, `Proofs.PHP.Names),
      (``name.relative, ``coverage.relative, `Proofs.PHP.Names),
      (``name.read_name, ``coverage.read_name, `Proofs.PHP.Names),
      (``word.finish, ``coverage.word_finish, `Proofs.PHP.ReadWord),
      (``word.classify, ``coverage.classify, `Proofs.PHP.ReadWord),
      (``word.read_word, ``coverage.read_word, `Proofs.PHP.ReadWord),
      (``label.label_byte, ``coverage.label_byte, `Proofs.PHP.Labels),
      (``label.tail_end, ``coverage.label_tail, `Proofs.PHP.Labels),
      (``label.label_end, ``coverage.label_end, `Proofs.PHP.Labels),
      (``label.variable_end, ``coverage.variable_end, `Proofs.PHP.Labels),
      (``comment.marker, ``coverage.marker, `Proofs.PHP.Comments),
      (``comment.boundary, ``coverage.comment_boundary, `Proofs.PHP.Comments),
      (``comment.block, ``coverage.block, `Proofs.PHP.Comments),
      (``comment.read_comment, ``coverage.read_comment, `Proofs.PHP.Comments),
      (``punctuation.branch, ``coverage.branch, `Proofs.PHP.Punctuation),
      (``punctuation.compound, ``coverage.compound, `Proofs.PHP.Punctuation),
      (``punctuation.read_punctuation, ``coverage.read_punctuation, `Proofs.PHP.Punctuation),
      (``project_kind, ``coverage.project_kind, `Proofs.PHP.Projection),
      (``read_byte, ``coverage.read_byte, `Proofs.PHP.Source),
      (``tags.byte_is, ``coverage.byte_is, `Proofs.PHP.Boundaries),
      (``tags.newline_width, ``coverage.newline_width, `Proofs.PHP.Boundaries),
      (``tags.closing_width, ``coverage.closing_width, `Proofs.PHP.Boundaries),
      (``tags.php_word, ``coverage.php_word, `Proofs.PHP.Opening),
      (``tags.tag_gap, ``coverage.tag_gap, `Proofs.PHP.Opening),
      (``tags.opening, ``coverage.opening, `Proofs.PHP.Opening),
      (``tags.html_end, ``coverage.html_end, `Proofs.PHP.Html),
      (``whitespace.space, ``coverage.space, `Proofs.PHP.Whitespace),
      (``whitespace.whitespace_end, ``coverage.whitespace_end, `Proofs.PHP.Whitespace),
      (``whitespace.blanks_end, ``coverage.blanks_end, `Proofs.PHP.Whitespace),
      (``initial.boundary, ``coverage.boundary, `Proofs.PHP.Echo),
      (``initial.letter, ``coverage.letter, `Proofs.PHP.Echo),
      (``initial.echo_word, ``coverage.echo_word, `Proofs.PHP.Echo),
      (``initial.echo_keyword, ``coverage.echo_keyword, `Proofs.PHP.Echo),
      (``initial.next_outside, ``coverage.next_outside, `Proofs.PHP.Outside),
      (``initial.paired, ``coverage.paired, `Proofs.PHP.Inside),
      (``initial.digit, ``coverage.digit, `Proofs.PHP.Inside),
      (``initial.next_inside, ``coverage.next_inside, `Proofs.PHP.Inside),
      (``initial.next_token, ``coverage.next_token, `Proofs.PHP.Scan),
      (``initial.script_after, ``coverage.script_after, `Proofs.PHP.Scan),
      (``initial.scan, ``coverage.scan, `Proofs.PHP.Scan),
      (``initial.parser.single, ``coverage.single, `Proofs.PHP.Transition),
      (``initial.parser.after_value, ``coverage.after_value, `Proofs.PHP.Transition),
      (``initial.parser.transition, ``coverage.transition, `Proofs.PHP.Transition),
      (``initial.parser.terminal, ``coverage.terminal, `Proofs.PHP.Driver),
      (``initial.parser.append, ``coverage.append, `Proofs.PHP.Driver),
      (``initial.parser.finish, ``coverage.finish, `Proofs.PHP.Driver),
      (``initial.parser.parse_tokens, ``coverage.parse_tokens, `Proofs.PHP.Driver),
      (``initial.parser.parse, ``coverage.parse, `Proofs.PHP.File)] do
    let proof := fn.appendAfter "_spec"
    checkModule fn `SeedbedPHP.Funs
    checkModule proof origin
    let .defnInfo _ ← getConstInfo fn | throwError "Expected a definition for {fn}"
    let .thmInfo p ← getConstInfo proof | throwError "Expected a theorem for {proof}"
    let .thmInfo w ← getConstInfo witness | throwError "Expected a theorem for {witness}"
    unless w.type.consumeMData.eqv p.type.consumeMData && w.value.consumeMData.isConstOf proof do
      throwError "Incorrect witness for {proof}"
    checkProof witness
  for decl in [``keyword.table_valid, ``name.read_name_progress, ``label.label_end_longest,
      ``label.variable_end_progress, ``comment.read_comment_progress,
      ``tags.closing_width_progress, ``tags.opening_progress, ``tags.html_end_progress,
      ``tags.html_end_span, ``Spec.PHP.HtmlSpan.unique, ``whitespace.whitespace_end_longest,
      ``Spec.PHP.blanksEnd_longest, ``Spec.PHP.blanksEnd_bound,
      ``whitespace.whitespace_end_progress, ``initial.echo_keyword_span, ``initial.next_outside_progress,
      ``initial.next_outside_eof, ``Spec.PHP.Initial.inside_bounds, ``Spec.PHP.Initial.parse_iff,
      ``Spec.PHP.Initial.error_excludes, ``Spec.PHP.Initial.derives_unique, ``Spec.PHP.Initial.decode_iff,
      ``Spec.PHP.Initial.encode_injective, ``Spec.PHP.Initial.encode_length, ``Spec.PHP.Initial.transition_bound,
      ``Spec.PHP.Initial.transition_eq, ``Spec.PHP.Initial.transition_hit, ``Spec.PHP.Initial.transition_miss,
      ``Spec.PHP.Initial.finish_mode, ``Spec.PHP.Initial.scan_ends, ``Spec.PHP.Initial.parse_encoded_iff,
      ``initial.parser.parse_derives, ``initial.parser.parse_error_excludes, ``initial.parser.parse_mixed,
      ``initial.parser.parse_echo_tag, ``Spec.PHP.Full.Forest.arity, ``Spec.PHP.Full.echo_file,
      ``Spec.PHP.Full.perform_sound, ``Spec.PHP.Full.replay_sound, ``Spec.PHP.Full.Derives.replay,
      ``Spec.PHP.Full.Forest.replay, ``Spec.PHP.Full.decode_iff, ``Spec.PHP.Full.derives_iff,
      ``Spec.PHP.Full.Derives.unique, ``Spec.PHP.Full.echo_trace, ``Spec.PHP.Full.projectKind_skip,
      ``Spec.PHP.Full.projectKind_eof, ``Spec.PHP.Full.projectKind_bound, ``Spec.PHP.Full.project_leaf,
      ``Spec.PHP.Full.project_initial, ``Spec.PHP.Full.embed_derives, ``initial.parser.parse_full_derivation,
      ``Spec.PHP.Full.Comment.first, ``Spec.PHP.Full.Comment.First.unique, ``Spec.PHP.Full.Comment.boundary_step,
      ``Spec.PHP.Full.Comment.unfinished_iff, ``Spec.PHP.Full.Comment.multi_bound, ``Spec.PHP.Full.Comment.progress,
      ``Spec.PHP.Full.Label.read_iff, ``Spec.PHP.Full.Label.miss_iff, ``Spec.PHP.Full.Label.progress,
      ``Spec.PHP.Full.Label.variable_iff, ``Spec.PHP.Full.Label.variable_progress, ``Spec.PHP.Full.Name.link_iff,
      ``Spec.PHP.Full.Name.tail_iff, ``Spec.PHP.Full.Name.tail_bounds, ``Spec.PHP.Full.Name.read_iff,
      ``Spec.PHP.Full.Name.progress, ``Spec.PHP.Full.Keyword.inventory, ``Spec.PHP.Full.Keyword.entry_bounds,
      ``Spec.PHP.Full.Keyword.entry_label, ``Spec.PHP.Full.Keyword.lookup_iff, ``Spec.PHP.Full.Keyword.candidate_iff,
      ``Spec.PHP.Full.Keyword.label_iff, ``Spec.PHP.Full.Keyword.outside_width, ``Spec.PHP.Full.Keyword.pack_bound,
      ``Spec.PHP.Full.Keyword.pack_fits, ``Spec.PHP.Full.Keyword.pack_injective, ``Spec.PHP.Full.Keyword.byKey_eq,
      ``Spec.PHP.Full.Keyword.byKey_iff, ``Spec.PHP.Full.Keyword.packedCandidate_eq,
      ``Spec.PHP.Full.Gap.Piece.progress, ``Spec.PHP.Full.Gap.advance_iff, ``Spec.PHP.Full.Gap.run_iff,
      ``Spec.PHP.Full.Gap.trivia_iff, ``Spec.PHP.Full.Gap.dead, ``Spec.PHP.Full.Gap.run_append,
      ``Spec.PHP.Full.Lookahead.Match.bounds, ``Spec.PHP.Full.Lookahead.best_iff,
      ``Spec.PHP.Full.Lookahead.miss_iff, ``Spec.PHP.Full.Lookahead.dead,
      ``Spec.PHP.Full.Lookahead.scan_eq, ``Spec.PHP.Full.Lookahead.find_iff,
      ``Spec.PHP.Full.Lookahead.absent_iff, ``Spec.PHP.Full.Lookahead.from_bounds,
      ``Spec.PHP.Full.Lookahead.read_bound, ``Spec.PHP.Full.Lookahead.ends_later,
      ``Spec.PHP.Full.Lookahead.longest, ``Spec.PHP.Full.Lookahead.longest_iff,
      ``Spec.PHP.Full.Lookahead.no_candidate, ``Spec.PHP.Full.Lookahead.read_longest,
      ``Spec.PHP.Full.Lookahead.Longest.read_eq, ``Spec.PHP.Full.Visibility.read_eq,
      ``Spec.PHP.Full.Visibility.bounds, ``Spec.PHP.Full.Word.read_iff,
      ``Spec.PHP.Full.Word.finish_bounds, ``Spec.PHP.Full.Word.classify_bounds,
      ``Spec.PHP.Full.Word.progress, ``word.read_word_progress,
      ``Spec.PHP.Full.Cast.inventory, ``Spec.PHP.Full.Cast.lookup_iff,
      ``Spec.PHP.Full.Cast.letters, ``Spec.PHP.Full.Cast.read_iff,
      ``Spec.PHP.Full.Cast.miss_iff, ``Spec.PHP.Full.Cast.bounds,
      ``cast.table_valid, ``cast.read_cast_progress,
      ``Spec.PHP.Full.Number.digit_bound, ``Spec.PHP.Full.Number.separator,
      ``Spec.PHP.Full.Number.decimal, ``Spec.PHP.Full.Number.hexadecimal,
      ``Spec.PHP.Full.Number.binary, ``Spec.PHP.Full.Number.octal,
      ``Spec.PHP.Full.Number.tail_sound, ``Spec.PHP.Full.Number.Tail.extend,
      ``Spec.PHP.Full.Number.Digits.le, ``Spec.PHP.Full.Number.width_sound,
      ``Spec.PHP.Full.Number.longest_iff, ``Spec.PHP.Full.Number.miss_iff,
      ``Spec.PHP.Full.Number.Longest.take_eq, ``Spec.PHP.Full.Number.width_bound,
      ``Spec.PHP.Full.Number.Whole.pos, ``Spec.PHP.Full.Number.Whole.le,
      ``Spec.PHP.Full.Number.whole_sound, ``Spec.PHP.Full.Number.whole_iff,
      ``Spec.PHP.Full.Number.whole_miss, ``Spec.PHP.Full.Number.whole_bound,
      ``Spec.PHP.Full.Punctuation.inventory, ``Spec.PHP.Full.Punctuation.lookup_iff,
      ``Spec.PHP.Full.Punctuation.Match.bounds, ``Spec.PHP.Full.Punctuation.atWidth_iff,
      ``Spec.PHP.Full.Punctuation.best_iff, ``Spec.PHP.Full.Punctuation.longest_iff,
      ``Spec.PHP.Full.Punctuation.miss_iff, ``Spec.PHP.Full.Punctuation.read_iff,
      ``Spec.PHP.Full.Punctuation.progress, ``Spec.PHP.Full.Punctuation.pair_eq,
      ``Spec.PHP.Full.Punctuation.triple_eq, ``Spec.PHP.Full.Punctuation.select_eq,
      ``Spec.PHP.Full.Punctuation.compound_hit, ``Spec.PHP.Full.Punctuation.compound_miss,
      ``punctuation.table_valid, ``punctuation.singles_valid, ``punctuation.read_punctuation_progress] do
    checkProof decl

end seedbed_php
