import Proofs.CSS.Action
import Proofs.CSS.Body
import Proofs.CSS.Build
import Proofs.CSS.Checked
import Proofs.CSS.Classify
import Proofs.CSS.Components
import Proofs.CSS.Dispatch
import Proofs.CSS.File
import Proofs.CSS.Forest
import Proofs.CSS.Head
import Proofs.CSS.Links
import Proofs.CSS.Parse
import Proofs.CSS.Parser
import Proofs.CSS.Perform
import Proofs.CSS.Priority
import Proofs.CSS.Row
import Proofs.CSS.Selector.Anb
import Proofs.CSS.Selector.AnbToken
import Proofs.CSS.Selector.Argument
import Proofs.CSS.Selector.Attribute
import Proofs.CSS.Selector.AttributeCheck
import Proofs.CSS.Selector.Member
import Proofs.CSS.Selector.NTerm
import Proofs.CSS.Selector.Namespace
import Proofs.CSS.Selector.Position
import Proofs.CSS.Selector.Pseudo
import Proofs.CSS.Selector.Read
import Proofs.CSS.Selector.Subject
import Proofs.CSS.Selector.TypeCheck
import Proofs.CSS.Storage
import Proofs.CSS.Tokenize
open Aeneas Aeneas.Std Result

namespace seedbed_css

theorem coverage.read_scalar : ∀ (src : Slice U8) (p : Usize),
    input.read_scalar src p ⦃ r => r.map specScalar = Spec.CSS.readScalar (specSource src) p.val ⦄ :=
  @input.read_scalar_spec

theorem coverage.starts_identifier : ∀ (src : Slice U8) (p : Usize),
    identifier.starts_identifier src p ⦃ r => r = Spec.CSS.startsIdentifier (specSource src) p.val ⦄ :=
  @identifier.starts_identifier_spec

theorem coverage.read_escaped : ∀ (src : Slice U8) (p : Usize),
    escape.read_escaped src p ⦃ r => specScalar r = Spec.CSS.readEscaped (specSource src) p.val ⦄ :=
  @escape.read_escaped_spec

theorem coverage.run_end : ∀ (src : Slice U8) (p : Usize) (k : run.CssRun),
    run.run_end src p k ⦃ r => r.val = Spec.CSS.runEnd (specSource src) p.val (run.specRun k) ⦄ :=
  @run.run_end_spec

theorem coverage.fallback_token : ∀ (src : Slice U8) (p : Usize),
    token.fallback_token src p ⦃ r => specToken r = Spec.CSS.fallbackToken (specSource src) p.val ⦄ :=
  @token.fallback_token_spec

theorem coverage.marker_token : ∀ (src : Slice U8) (p : Usize),
    marker.marker_token src p ⦃ r => r.map specToken = Spec.CSS.markerToken (specSource src) p.val ⦄ :=
  @marker.marker_token_spec

theorem coverage.comment_token : ∀ (src : Slice U8) (p : Usize),
    comment.comment_token src p ⦃ r => r.map specToken = Spec.CSS.commentToken (specSource src) p.val ⦄ :=
  @comment.comment_token_spec

theorem coverage.string_token : ∀ (src : Slice U8) (p : Usize),
    quoted.string_token src p ⦃ r => r.map specToken = Spec.CSS.stringToken (specSource src) p.val ⦄ :=
  @quoted.string_token_spec

theorem coverage.number_end : ∀ (src : Slice U8) (p : Usize),
    number.number_end src p ⦃ r => r.map (·.val) = Spec.CSS.numberEnd (specSource src) p.val ⦄ :=
  @number.number_end_spec

theorem coverage.numeric_token : ∀ (src : Slice U8) (p : Usize),
    number.numeric_token src p ⦃ r => r.map specToken = Spec.CSS.numericToken (specSource src) p.val ⦄ :=
  @number.numeric_token_spec

theorem coverage.prefixed_token : ∀ (src : Slice U8) (p : Usize),
    prefixed.prefixed_token src p ⦃ r => r.map specToken = Spec.CSS.prefixedToken (specSource src) p.val ⦄ :=
  @prefixed.prefixed_token_spec

theorem coverage.name_matches : ∀ (src : Slice U8) (p stop : Usize) (word : Slice U8),
    spelling.name_matches src p stop word ⦃ r => r =
      Spec.CSS.nameMatches (specSource src) p.val stop.val (specSource word) ⦄ :=
  @spelling.name_matches_spec

theorem coverage.name_prefix_end : ∀ (src : Slice U8) (p stop : Usize) (word : Slice U8),
    spelling.name_prefix_end src p stop word ⦃ r => r.map (·.val) =
      Spec.CSS.namePrefixEnd (specSource src) p.val stop.val (specSource word) ⦄ :=
  @spelling.name_prefix_end_spec

theorem coverage.pseudo_role : ∀ (src : Slice U8) (p stop : Usize),
    selectors.pseudo_role src p stop ⦃ r => r.map selectors.specPseudo =
      Spec.CSS.Selector.pseudoRole (specSource src) p.val stop.val ⦄ :=
  @selectors.pseudo_role_spec

theorem coverage.namespace_bound : ∀ (src : Slice U8) (p stop : Usize) (names : Slice (alloc.vec.Vec U32)),
    selectors.namespace.namespace_bound src p stop names ⦃ r => r =
      Spec.CSS.Selector.namespaceBound (specSource src) p.val stop.val
        (names.val.map selectors.namespace.specName) ⦄ :=
  @selectors.namespace.namespace_bound_spec

theorem coverage.attribute_step : ∀ (src : Slice U8) (a : selectors.attribute.CssAttribute) (t : token.Token),
    selectors.attribute.attribute_step src a t ⦃ r => selectors.attribute.specAttribute r =
      Spec.CSS.Selector.attributeStep (specSource src) (selectors.attribute.specAttribute a) (specToken t) ⦄ :=
  @selectors.attribute.attribute_step_spec

theorem coverage.attribute_complete : ∀ (a : selectors.attribute.CssAttribute),
    selectors.attribute.attribute_complete a ⦃ r => r =
      Spec.CSS.Selector.attributeComplete (selectors.attribute.specAttribute a) ⦄ :=
  @selectors.attribute.attribute_complete_spec

theorem coverage.advance_attribute : ∀ (src : Slice U8) (names : Slice (alloc.vec.Vec U32))
    (a : selectors.check.CssAttributeCursor) (t : token.Token),
    selectors.check.advance_attribute src names a t ⦃ r =>
      selectors.check.specResult selectors.check.specCursor r =
        Spec.CSS.Selector.advanceAttribute (specSource src) (names.val.map selectors.namespace.specName)
          (selectors.check.specCursor a) (specToken t) ⦄ :=
  @selectors.check.advance_attribute_spec

theorem coverage.selector_step : ∀ (src : Slice U8) (p : selectors.position.CssPosition) (t : token.Token),
    selectors.position.selector_step src p t ⦃ r => selectors.position.specPosition r =
      Spec.CSS.Selector.selectorStep (specSource src) (selectors.position.specPosition p) (specToken t) ⦄ :=
  @selectors.position.selector_step_spec

theorem coverage.selector_complete : ∀ (p : selectors.position.CssPosition),
    selectors.position.selector_complete p ⦃ r => r =
      Spec.CSS.Selector.selectorComplete (selectors.position.specPosition p) ⦄ :=
  @selectors.position.selector_complete_spec

theorem coverage.advance_selector : ∀ (src : Slice U8) (names : Slice (alloc.vec.Vec U32))
    (c : selectors.check.CssSelectorCursor) (t : token.Token),
    selectors.check.advance_selector src names c t ⦃ r =>
      selectors.check.specResult selectors.check.specSelectorCursor r =
        Spec.CSS.Selector.advanceSelector (specSource src) (names.val.map selectors.namespace.specName)
          (selectors.check.specSelectorCursor c) (specToken t) ⦄ :=
  @selectors.check.advance_selector_spec

theorem coverage.pseudo_step : ∀ (s : selectors.subject.CssSubject) (role : selectors.pseudos.CssPseudo)
    (double functional realOnly : Bool),
    selectors.subject.pseudo_step s role double functional realOnly ⦃ r =>
      r.map selectors.subject.specSubject =
        Spec.CSS.Selector.pseudoStep (selectors.subject.specSubject s) (selectors.specPseudo role)
          double functional realOnly ⦄ :=
  @selectors.subject.pseudo_step_spec

theorem coverage.read_pseudo : ∀ (src : Slice U8) (t : token.Token) (double : Bool)
    (c : selectors.read.CssPseudoContext),
    selectors.read.read_pseudo src t double c ⦃ r => selectors.check.specResult selectors.read.specUse r =
      Spec.CSS.Selector.readPseudo (specSource src) (specToken t) double (selectors.read.specContext c) ⦄ :=
  @selectors.read.read_pseudo_spec

theorem coverage.argument_step : ∀ (src : Slice U8) (a : selectors.argument.CssArgument) (t : token.Token),
    selectors.argument.argument_step src a t ⦃ r => selectors.argument.specArgument r =
      Spec.CSS.Selector.argumentStep (specSource src) (selectors.argument.specArgument a) (specToken t) ⦄ :=
  @selectors.argument.argument_step_spec

theorem coverage.argument_complete : ∀ (a : selectors.argument.CssArgument),
    selectors.argument.argument_complete a ⦃ r => r =
      Spec.CSS.Selector.argumentComplete (selectors.argument.specArgument a) ⦄ :=
  @selectors.argument.argument_complete_spec

theorem coverage.n_term : ∀ (src : Slice U8) (p stop : Usize),
    selectors.n_term.n_term src p stop ⦃ r => r.map selectors.n_term.specNTerm =
      Spec.CSS.Selector.nTerm (specSource src) p.val stop.val ⦄ :=
  @selectors.n_term.n_term_spec

theorem coverage.anb_token : ∀ (src : Slice U8) (t : token.Token),
    selectors.anb_token.anb_token src t ⦃ r => selectors.anb_token.specAnbToken r =
      Spec.CSS.Selector.anbToken (specSource src) (specToken t) ⦄ :=
  @selectors.anb_token.anb_token_spec

theorem coverage.anb_step : ∀ (src : Slice U8) (a : selectors.anb.CssAnb) (t : token.Token) (allow : Bool),
    selectors.anb.anb_step src a t allow ⦃ r => selectors.anb.specAnb r =
      Spec.CSS.Selector.anbStep (specSource src) (selectors.anb.specAnb a) (specToken t) allow ⦄ :=
  @selectors.anb.anb_step_spec

theorem coverage.anb_complete : ∀ (a : selectors.anb.CssAnb),
    selectors.anb.anb_complete a ⦃ r => r = Spec.CSS.Selector.anbComplete (selectors.anb.specAnb a) ⦄ :=
  @selectors.anb.anb_complete_spec

theorem coverage.advance_member : ∀ (src : Slice U8) (names : Slice (alloc.vec.Vec U32))
    (m : selectors.member.CssSelectorMember) (t : token.Token) (nesting : Bool),
    selectors.member.advance_member src names m t nesting ⦃ r =>
      selectors.check.specResult selectors.member.specStep r =
        Spec.CSS.Selector.advanceMember (specSource src) (names.val.map selectors.namespace.specName)
          (selectors.member.specMember m) (specToken t) nesting ⦄ :=
  @selectors.member.advance_member_spec

theorem coverage.unquoted_url : ∀ (src : Slice U8) (p : Usize),
    url.unquoted_url src p ⦃ r => (specKind r.1, r.2.val) =
      Spec.CSS.unquotedUrl (specSource src) p.val ⦄ :=
  @url.unquoted_url_spec

theorem coverage.ident_like : ∀ (src : Slice U8) (p : Usize),
    ident.ident_like src p ⦃ r => r.map specToken = Spec.CSS.identLike (specSource src) p.val ⦄ :=
  @ident.ident_like_spec

theorem coverage.scan : ∀ (src : Slice U8) (p : Usize),
    scan.scan src p ⦃ r => specToken r = Spec.CSS.scan (specSource src) p.val ⦄ :=
  @scan.scan_spec

theorem coverage.tokenize : ∀ (src : Slice U8), src.length < Usize.max →
    tokenize.tokenize src ⦃ r => r.val.map specToken = Spec.CSS.tokenize (specSource src) ⦄ :=
  @tokenize.tokenize_spec

theorem coverage.valid_body_row : ∀ (rows : Slice row.Row) (size i : Usize),
    row.valid_body_row rows size i ⦃ b =>
      b = true ↔ Spec.CSS.ValidBodyRow (rows.val.map specRow) size.val i.val ⦄ :=
  @row.valid_body_row_spec

theorem coverage.check_body : ∀ (rows : Slice row.Row) (size stop : Usize),
    body.check_body rows size stop ⦃ b =>
      b = true ↔ Spec.CSS.BodyPrefix (rows.val.map specRow) size.val stop.val ⦄ :=
  @body.check_body_spec

theorem coverage.check : ∀ (rows : Slice row.Row) (size : Usize),
    file.check rows size ⦃ b => b = true ↔ Spec.CSS.File (rows.val.map specRow) size.val ⦄ :=
  @file.check_spec

theorem coverage.component_links : ∀ ts : Slice token.Token,
    links.component_links ts ⦃ r => specLinks r = Spec.CSS.componentEnds (ts.val.map specToken) ⦄ :=
  @links.component_links_spec

theorem coverage.component_end : ∀ (table : links.CssLinks) (i : Usize),
    links.component_end table i ⦃ r => r.val = Spec.CSS.componentEnd (specLinks table) i.val ⦄ :=
  @links.component_end_spec

theorem coverage.is_important : ∀ (src : Slice U8) (ts : Slice token.Token) (i : Usize),
    priority.is_important src ts i ⦃ b =>
      b = Spec.CSS.important (specSource src) (ts.val.map specToken) i.val ⦄ :=
  @priority.is_important_spec

theorem coverage.declaration_head : ∀ (src : Slice U8) (ts : Slice token.Token) (i : Usize),
    head.declaration_head src ts i ⦃ r => r.map (fun p => (p.1.val, p.2)) =
      Spec.CSS.declarationHead (specSource src) (ts.val.map specToken) i.val ⦄ :=
  @head.declaration_head_spec

theorem coverage.classify : ∀ (src : Slice U8) (ts : Slice token.Token) (table : links.CssLinks)
    (i : Usize) (nested : Bool), classify.classify src ts table i nested ⦃ r => specBranch r =
      Spec.CSS.classify (specSource src) (ts.val.map specToken) (specLinks table) i.val nested ⦄ :=
  @classify.classify_spec

theorem coverage.action : ∀ (top parent : row.CssBranch) (k : token.CssKind),
    dispatch.action top parent k ⦃ r => specAction r =
      Spec.CSS.action (specBranch top) (specBranch parent) (specKind k) ⦄ :=
  @dispatch.action_spec

theorem coverage.open_group : ∀ (top : row.CssBranch) (k : token.CssKind),
    dispatch.open_group top k ⦃ r => r.map specBranch = Spec.CSS.openGroup (specBranch top) (specKind k) ⦄ :=
  @dispatch.open_group_spec

theorem coverage.parse : ∀ (src : Slice U8), 3 * src.length + 2 ≤ Usize.max →
    parser.parse src ⦃ r => r.val.map specRow = Spec.CSS.parse (specSource src) ⦄ :=
  @parser.parse_spec

theorem coverage.parse_checked : ∀ (src : Slice U8), 3 * src.length + 2 ≤ Usize.max →
    stylesheet.parse_checked src ⦃ r => ∀ out,
      r.map (fun v => v.val.map specRow) = out ↔ Spec.CSS.Checked (specSource src) out ⦄ :=
  @stylesheet.parse_checked_spec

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
  let mut checked : NameSet := {}
  for (fn, spec, specModule, proofModule, witness) in [
      (``input.read_scalar, ``Spec.CSS.readScalar, `Spec.CSS.Input, `Proofs.CSS.Read, ``coverage.read_scalar),
      (``identifier.starts_identifier, ``Spec.CSS.startsIdentifier, `Spec.CSS.Identifier,
        `Proofs.CSS.Identifier, ``coverage.starts_identifier),
      (``escape.read_escaped, ``Spec.CSS.readEscaped, `Spec.CSS.Escape,
        `Proofs.CSS.Escape, ``coverage.read_escaped),
      (``run.run_end, ``Spec.CSS.runEnd, `Spec.CSS.Run, `Proofs.CSS.Run, ``coverage.run_end),
      (``token.fallback_token, ``Spec.CSS.fallbackToken, `Spec.CSS.Token,
        `Proofs.CSS.Token, ``coverage.fallback_token),
      (``marker.marker_token, ``Spec.CSS.markerToken, `Spec.CSS.Marker,
        `Proofs.CSS.Marker, ``coverage.marker_token),
      (``comment.comment_token, ``Spec.CSS.commentToken, `Spec.CSS.Comment,
        `Proofs.CSS.Comment, ``coverage.comment_token),
      (``quoted.string_token, ``Spec.CSS.stringToken, `Spec.CSS.Quoted,
        `Proofs.CSS.Quoted, ``coverage.string_token),
      (``number.number_end, ``Spec.CSS.numberEnd, `Spec.CSS.Number, `Proofs.CSS.Number, ``coverage.number_end),
      (``number.numeric_token, ``Spec.CSS.numericToken, `Spec.CSS.Number,
        `Proofs.CSS.Number, ``coverage.numeric_token),
      (``prefixed.prefixed_token, ``Spec.CSS.prefixedToken, `Spec.CSS.Prefixed,
        `Proofs.CSS.Prefixed, ``coverage.prefixed_token),
      (``spelling.name_matches, ``Spec.CSS.nameMatches, `Spec.CSS.Spelling,
        `Proofs.CSS.Spelling, ``coverage.name_matches),
      (``spelling.name_prefix_end, ``Spec.CSS.namePrefixEnd, `Spec.CSS.Spelling,
        `Proofs.CSS.Spelling, ``coverage.name_prefix_end),
      (``selectors.pseudo_role, ``Spec.CSS.Selector.pseudoRole, `Spec.CSS.Selector.Name,
        `Proofs.CSS.Selector.Pseudo, ``coverage.pseudo_role),
      (``selectors.namespace.namespace_bound, ``Spec.CSS.Selector.namespaceBound,
        `Spec.CSS.Selector.Namespace, `Proofs.CSS.Selector.Namespace, ``coverage.namespace_bound),
      (``selectors.attribute.attribute_step, ``Spec.CSS.Selector.attributeStep,
        `Spec.CSS.Selector.Attribute, `Proofs.CSS.Selector.Attribute, ``coverage.attribute_step),
      (``selectors.attribute.attribute_complete, ``Spec.CSS.Selector.attributeComplete,
        `Spec.CSS.Selector.Attribute, `Proofs.CSS.Selector.Attribute, ``coverage.attribute_complete),
      (``selectors.check.advance_attribute, ``Spec.CSS.Selector.advanceAttribute,
        `Spec.CSS.Selector.AttributeCheck, `Proofs.CSS.Selector.AttributeCheck, ``coverage.advance_attribute),
      (``selectors.position.selector_step, ``Spec.CSS.Selector.selectorStep,
        `Spec.CSS.Selector.Position, `Proofs.CSS.Selector.Position, ``coverage.selector_step),
      (``selectors.position.selector_complete, ``Spec.CSS.Selector.selectorComplete,
        `Spec.CSS.Selector.Position, `Proofs.CSS.Selector.Position, ``coverage.selector_complete),
      (``selectors.check.advance_selector, ``Spec.CSS.Selector.advanceSelector,
        `Spec.CSS.Selector.TypeCheck, `Proofs.CSS.Selector.TypeCheck, ``coverage.advance_selector),
      (``selectors.subject.pseudo_step, ``Spec.CSS.Selector.pseudoStep,
        `Spec.CSS.Selector.Subject, `Proofs.CSS.Selector.Subject, ``coverage.pseudo_step),
      (``selectors.read.read_pseudo, ``Spec.CSS.Selector.readPseudo,
        `Spec.CSS.Selector.Read, `Proofs.CSS.Selector.Read, ``coverage.read_pseudo),
      (``selectors.argument.argument_step, ``Spec.CSS.Selector.argumentStep,
        `Spec.CSS.Selector.Argument, `Proofs.CSS.Selector.Argument, ``coverage.argument_step),
      (``selectors.argument.argument_complete, ``Spec.CSS.Selector.argumentComplete,
        `Spec.CSS.Selector.Argument, `Proofs.CSS.Selector.Argument, ``coverage.argument_complete),
      (``selectors.n_term.n_term, ``Spec.CSS.Selector.nTerm,
        `Spec.CSS.Selector.NTerm, `Proofs.CSS.Selector.NTerm, ``coverage.n_term),
      (``selectors.anb_token.anb_token, ``Spec.CSS.Selector.anbToken,
        `Spec.CSS.Selector.AnbToken, `Proofs.CSS.Selector.AnbToken, ``coverage.anb_token),
      (``selectors.anb.anb_step, ``Spec.CSS.Selector.anbStep,
        `Spec.CSS.Selector.Anb, `Proofs.CSS.Selector.Anb, ``coverage.anb_step),
      (``selectors.anb.anb_complete, ``Spec.CSS.Selector.anbComplete,
        `Spec.CSS.Selector.Anb, `Proofs.CSS.Selector.Anb, ``coverage.anb_complete),
      (``selectors.member.advance_member, ``Spec.CSS.Selector.advanceMember,
        `Spec.CSS.Selector.Member, `Proofs.CSS.Selector.Member, ``coverage.advance_member),
      (``url.unquoted_url, ``Spec.CSS.unquotedUrl, `Spec.CSS.Url,
        `Proofs.CSS.Url, ``coverage.unquoted_url),
      (``ident.ident_like, ``Spec.CSS.identLike, `Spec.CSS.Ident, `Proofs.CSS.Ident, ``coverage.ident_like),
      (``scan.scan, ``Spec.CSS.scan, `Spec.CSS.Scan, `Proofs.CSS.Scan, ``coverage.scan),
      (``row.valid_body_row, ``Spec.CSS.ValidBodyRow, `Spec.CSS.Row,
        `Proofs.CSS.Row, ``coverage.valid_body_row),
      (``body.check_body, ``Spec.CSS.BodyPrefix, `Spec.CSS.Body, `Proofs.CSS.Body, ``coverage.check_body),
      (``file.check, ``Spec.CSS.File, `Spec.CSS.File, `Proofs.CSS.File, ``coverage.check),
      (``links.component_links, ``Spec.CSS.componentEnds, `Spec.CSS.Components,
        `Proofs.CSS.Links, ``coverage.component_links),
      (``links.component_end, ``Spec.CSS.componentEnd, `Spec.CSS.Links, `Proofs.CSS.Links, ``coverage.component_end),
      (``priority.is_important, ``Spec.CSS.important, `Spec.CSS.Priority,
        `Proofs.CSS.Priority, ``coverage.is_important),
      (``head.declaration_head, ``Spec.CSS.declarationHead, `Spec.CSS.Head,
        `Proofs.CSS.Head, ``coverage.declaration_head),
      (``classify.classify, ``Spec.CSS.classify, `Spec.CSS.Classify,
        `Proofs.CSS.Classify, ``coverage.classify),
      (``dispatch.action, ``Spec.CSS.action, `Spec.CSS.Action, `Proofs.CSS.Dispatch, ``coverage.action),
      (``dispatch.open_group, ``Spec.CSS.openGroup, `Spec.CSS.Action,
        `Proofs.CSS.Dispatch, ``coverage.open_group),
      (``parser.parse, ``Spec.CSS.parse, `Spec.CSS.Parse, `Proofs.CSS.Parser, ``coverage.parse),
      (``stylesheet.parse_checked, ``Spec.CSS.Checked, `Spec.CSS.Checked,
        `Proofs.CSS.Checked, ``coverage.parse_checked),
      (``tokenize.tokenize, ``Spec.CSS.tokenize, `Spec.CSS.Tokenize,
        `Proofs.CSS.Tokenize, ``coverage.tokenize)] do
    let proof := fn.appendAfter "_spec"
    checkModule fn `SeedbedCSS.Funs
    checkModule spec specModule
    checkModule proof proofModule
    let .thmInfo p ← getConstInfo proof | throwError "Expected a theorem for {proof}"
    let .thmInfo w ← getConstInfo witness | throwError "Expected a theorem for {witness}"
    for decl in [fn, spec] do
      let .defnInfo _ ← getConstInfo decl | throwError "Expected a definition for {decl}"
      unless (p.type.find? (·.isConstOf decl)).isSome do
        throwError "{proof} must relate {fn} to {spec}"
    unless w.type.consumeMData.eqv p.type.consumeMData && w.value.consumeMData.isConstOf proof do
      throwError "Incorrect witness for {proof}"
    checkProof witness
    if checked.contains witness then
      throwError "Duplicate coverage witness {witness}"
    checked := checked.insert witness
  for (decl, _) in env.constants.map₂.toList do
    if decl.getPrefix == `seedbed_css.coverage && !checked.contains decl then
      throwError "Unregistered coverage witness {decl}"
  for decl in [``Spec.CSS.readScalar_progress, ``Spec.CSS.peek_zero, ``Spec.CSS.startsIdentifier_live,
      ``Spec.CSS.readEscaped_progress, ``Spec.CSS.runPoint_progress, ``run.run_end_longest,
      ``Spec.CSS.fallbackToken_advances, ``Spec.CSS.fallbackToken_eof,
      ``Spec.CSS.markerToken_advances, ``Spec.CSS.markerToken_bom,
      ``Spec.CSS.commentToken_advances, ``Spec.CSS.commentEnd_first,
      ``Spec.CSS.stringToken_advances, ``Spec.CSS.stringTail_eof, ``Spec.CSS.stringTail_newline,
      ``Spec.CSS.numberEnd_progress, ``Spec.CSS.identifierRun_progress, ``Spec.CSS.numericToken_advances,
      ``Spec.CSS.prefixedToken_advances, ``Spec.CSS.prefixedToken_name,
      ``Spec.CSS.Spelling.length_le, ``Spec.CSS.nameMatches_exact,
      ``Spec.CSS.namePrefixEnd_exact, ``Spec.CSS.namePrefixEnd_full,
      ``Spec.CSS.Selector.folded_iff, ``Spec.CSS.Selector.pseudoRole_iff,
      ``selectors.table_valid, ``selectors.name_key_spec, ``selectors.pseudo_role_exact,
      ``Spec.CSS.Selector.namespaceBound_iff, ``selectors.namespace.same_name_spec,
      ``Spec.CSS.Selector.advanceAttribute_origin, ``Spec.CSS.Selector.advanceAttribute_unknown,
      ``Spec.CSS.Selector.shift_comment,
      ``Spec.CSS.Selector.advanceSelector_origin, ``Spec.CSS.Selector.advanceSelector_unknown,
      ``Spec.CSS.Selector.pseudoStep_realOnly,
      ``Spec.CSS.Selector.readPseudo_nested, ``Spec.CSS.Selector.readPseudo_error,
      ``Spec.CSS.Selector.reservedName_iff, ``Spec.CSS.Selector.invalid_absorbs,
      ``Spec.CSS.Selector.digitTail_step, ``Spec.CSS.Selector.nTerm_eq, ``Spec.CSS.Selector.anb_filter_iff,
      ``Spec.CSS.Selector.advanceMember_origin,
      ``Spec.CSS.urlTail_close, ``Spec.CSS.urlTail_eof, ``Spec.CSS.urlTail_bad, ``Spec.CSS.urlTail_bounds,
      ``Spec.CSS.urlSpaces_exact, ``Spec.CSS.urlForm_advances, ``Spec.CSS.identLike_advances,
      ``Spec.CSS.scan_advances, ``Spec.CSS.scan_eof_iff, ``Spec.CSS.tokenization_unique, ``scan.scan_outcome,
      ``Spec.CSS.Trace.ordered, ``Spec.CSS.Trace.covers, ``tokenize.tokenize_exact, ``tokenize.tokenize_lossless,
      ``Spec.CSS.Means.unique, ``Spec.CSS.Means.encode, ``Spec.CSS.Means.full, ``Spec.CSS.Layout.forest,
      ``Spec.CSS.Layout.children, ``body.children_spec,
      ``Spec.CSS.File.interpret, ``Spec.CSS.File.trailer,
      ``Spec.CSS.componentEnds_bounds, ``Spec.CSS.Pairing.Represents.opening,
      ``Spec.CSS.Pairing.Represents.plain, ``Spec.CSS.Pairing.Represents.closing,
      ``Spec.CSS.componentEnd_bounds, ``links.close_for_spec, ``links.closes_spec,
      ``priority.skip_trivia_spec, ``priority.item_end_spec,
      ``Spec.CSS.customPrefix_exact, ``Spec.CSS.declarationHead_colon,
      ``Spec.CSS.firstBrace_step, ``Spec.CSS.classify_cases,
      ``Spec.CSS.Build.Built.beginMark, ``Spec.CSS.Build.Built.leaf,
      ``Spec.CSS.Build.Full.value, ``Spec.CSS.Build.Ready.endMark,
      ``Spec.CSS.Build.count_endMark, ``Spec.CSS.Build.tokens_leaf, ``Spec.CSS.Build.tokens_endMark,
      ``parser.CssBuild.Valid.depth, ``parser.CssBuild.Valid.count,
      ``parser.CssBuild.empty_spec, ``parser.CssBuild.at_depth_spec,
      ``parser.CssBuild.begin_mark_spec, ``parser.CssBuild.leaf_spec, ``parser.CssBuild.end_mark_spec,
      ``Spec.CSS.Build.Ready.act, ``Spec.CSS.Build.tokens_act, ``Spec.CSS.Build.count_act,
      ``Spec.CSS.Build.act_close, ``Spec.CSS.Build.act_mismatch, ``Spec.CSS.Build.act_priority,
      ``parser.CssBuild.finish_item_spec, ``parser.CssBuild.shift_spec,
      ``parser.CssBuild.act_spec, ``parser.CssBuild.act_step,
      ``Spec.CSS.Build.closing_iff, ``Spec.CSS.Build.runs_iff, ``Spec.CSS.Build.walk_trace,
      ``Spec.CSS.parse_exact, ``Spec.CSS.exact_unique, ``Spec.CSS.parse_properties,
      ``Spec.CSS.parse_lossless, ``Spec.CSS.parse_tree, ``Spec.CSS.tree_unique, ``Spec.CSS.Tree.encode,
      ``parser.CssBuild.walk_loop_spec, ``parser.CssBuild.drain_loop_spec,
      ``parser.CssBuild.drain_spec, ``parser.CssBuild.trailer_spec,
      ``parser.parse_exact, ``parser.parse_lossless, ``parser.parse_passes,
      ``Spec.CSS.checked_iff, ``Spec.CSS.checked_unique,
      ``stylesheet.parse_checked_eq, ``stylesheet.parse_checked_lossless,
      ``Spec.CSS.Trace.total, ``Spec.CSS.Trace.unique, ``Spec.CSS.Trace.exact_iff,
      ``Spec.CSS.Trace.final_eof, ``Spec.CSS.Trace.length_bound, ``Spec.CSS.Trace.lossless] do
    checkProof decl

end seedbed_css
