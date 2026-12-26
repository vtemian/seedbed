import Proofs.TypeScript.Check.FullChoiceImportClauseCheckMarks
import Proofs.TypeScript.Check.FullDeclareReads
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.import_clause_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceImportClauseCheck.group

private def Shape.of : Full.Kind → Shape
  | .importClause => .Clause
  | .importDeclaration => .Import
  | .importEqualsDeclaration => .Alias
  | .exportDeclaration => .Export
  | .exportSpecifier => .Specifier
  | _ => .Other

private theorem shape_eq (t : Tag) : shape t = ok (.of t.view) := by
  cases t <;> simp only [shape, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem named_imports_eq (t : Tag) :
    named_imports t = ok (t.view == .namedImports) := by
  cases t <;> rfl

private theorem type_specifier_eq (t : Tag) :
    type_specifier t = ok (t.view == .importSpecifier || t.view == .exportSpecifier) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem defer_word_eq (k : token.TokenKind) :
    defer_word k = ok (specTokenKind k == .kwDefer) := by
  cases k <;> rfl

private theorem type_word_eq (k : token.TokenKind) :
    type_word k = ok (specTokenKind k == .kwType) := by
  cases k <;> rfl

variable {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem marked_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) :
    marked x h info.tag ⦃ r => r = Full.typeSpecifier n ⦄ := by
  rw [marked, Full.type_specifier_eq]
  simp only [type_specifier_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .importSpecifier || n.kind == .exportSpecifier with
  | false => exact (WP.spec_ok _).mpr rfl
  | true => exact module_placement.flag_spec all node 0#usize

private def finder (x : SourceFile) (h : Handle) (slot : Usize) : Finder text.Span where
  run i := first_typed_loop i x h slot
  test k info := marked x k info.tag
  out info := info.span

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (finder x h slot).Unroll x h slot := by
  intro i
  simp only [finder]
  rw [first_typed_loop]
  rfl

private theorem typed_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    typed x h ⦃ r => ∃ got, r = got.map Header.span ∧
      roles.Viewed got ((n.childrenAt "elements").find? Full.typeSpecifier) ⦄ := by
  rw [typed]
  apply WP.spec_bind (roles.locate_spec (key := 47#usize) (role := "elements") all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1]
    exact (WP.spec_ok _).mpr ⟨none, rfl, .none⟩
  | @some slot pos =>
    exact Finder.spec (finder x h slot) all node pos (unroll x h slot) Full.typeSpecifier
      (fun present good => marked_spec all present good) 0#usize

private theorem phase_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    phase x h ⦃ r => r = if n.slotToken 1 == some .kwDefer then Phase.Deferred
      else if n.slotToken 1 == some .kwType then Phase.Typed else Phase.Ordinary ⦄ := by
  rw [phase]
  apply WP.spec_bind (word_of all node 1#usize)
  intro got eq
  change _ = n.slotToken 1 at eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr rfl
  | some entry =>
    obtain ⟨role, value⟩ := entry
    cases value <;> try exact (WP.spec_ok _).mpr rfl
    rename_i word
    cases word with
    | none => exact (WP.spec_ok _).mpr rfl
    | some k =>
      simp only [defer_word_eq, type_word_eq, Std.bind_ok, Option.bind_some, Option.map_some,
        Option.some_beq_some]
      rcases Bool.eq_false_or_eq_true (specTokenKind k == .kwDefer) with p | p <;>
        rcases Bool.eq_false_or_eq_true (specTokenKind k == .kwType) with q | q <;>
        simp only [p, q] <;> exact (WP.spec_ok _).mpr rfl

private theorem deferred_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {span : text.Span} (at_ : specSpan span = n.span) :
    deferred x h span ⦃ r => Found r (Full.deferredClause n) ⦄ := by
  rw [deferred, Full.deferredClause]
  apply WP.spec_bind (signatures.has_spec (key := 4#usize) (role := "name") all node rfl)
  rintro _ rfl
  cases n.hasRole "name" with
  | true => exact report_spec (marks.emit_defer_default_spec _ _ at_)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 49#usize) (role := "namedBindings") all node rfl)
    intro got found
    generalize n.atRole "namedBindings" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key v good =>
      simp only [named_imports_eq, good.tag, Std.bind_ok, Option.any_some]
      rcases Bool.eq_false_or_eq_true (v.kind == .namedImports) with p | p <;> simp only [p]
      · exact report_spec (marks.emit_defer_named_spec _ _ at_)
      · exact (WP.spec_ok _).mpr .none

variable {src : Slice U8}

private theorem types_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {span : text.Span} (at_ : specSpan span = n.span) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    types src x h span ⦃ r => Found r (Full.typedClause env n) ⦄ := by
  rw [types, Full.typedClause]
  apply WP.spec_bind (roles.first_spec (key := 49#usize) (role := "namedBindings") all node rfl)
  intro got found
  generalize n.atRole "namedBindings" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key names present =>
    rw [Option.bind_some]
    apply WP.spec_bind (signatures.has_spec (key := 4#usize) (role := "name") all node rfl)
    rintro _ rfl
    cases n.hasRole "name" with
    | true => exact report_spec (marks.emit_type_default_spec _ _ at_)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (typed_spec all present)
      rintro _ ⟨hit, rfl, seen⟩
      generalize (names.childrenAt "elements").find? _ = answer at seen ⊢
      cases seen with
      | none => exact (WP.spec_ok _).mpr .none
      | @some bad v good =>
        have head : bad.span.start.val = v.span.start := congrArg Span.start good.span
        simp only [Option.map_some, Option.bind_some, Full.Modules.token_eq, ← head]
        apply WP.spec_bind (operand.token_at_spec src x bad.span.start env bytes kind)
        intro word eq
        rw [← eq]
        cases word with
        | none => exact (WP.spec_ok _).mpr .none
        | some => exact report_spec (marks.emit_type_import_spec _ _ rfl)

private theorem exported_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    exported src x h ⦃ r => Found r (Full.Declares.exportedTypes env n) ⦄ := by
  rw [exported, Full.Declares.exportedTypes]
  apply WP.spec_bind (module_placement.flag_spec all node 1#usize)
  rintro _ rfl
  change (if n.slotFlag 1 then _ else _) ⦃ _ ⦄
  cases n.slotFlag 1 with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.first_spec (key := 55#usize) (role := "exportClause") all node rfl)
    intro got found
    generalize n.atRole "exportClause" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key names present =>
      rw [Option.bind_some]
      apply WP.spec_bind (typed_spec all present)
      rintro _ ⟨hit, rfl, seen⟩
      generalize (names.childrenAt "elements").find? _ = answer at seen ⊢
      cases seen with
      | none => exact (WP.spec_ok _).mpr .none
      | @some bad v good =>
        have head : bad.span.start.val = v.span.start := congrArg Span.start good.span
        simp only [Option.map_some, Option.bind_some, ← head]
        apply WP.spec_bind (operand.token_at_spec src x bad.span.start env bytes kind)
        intro word eq
        rw [← eq]
        cases word with
        | none => exact (WP.spec_ok _).mpr .none
        | some => exact report_spec (marks.emit_type_export_spec _ _ rfl)

private theorem alias_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (on : n.kind = .importEqualsDeclaration) {info : Header} (hdr : HeaderRel info n) :
    «alias» x h info ⦃ r => Found r (Full.Declares.aliased n) ⦄ := by
  rw [«alias», Full.Declares.aliased]
  apply WP.spec_bind (ambient_check.declared_spec (slot := 0#usize) all node (by rw [on]; rfl))
  intro got eq
  rw [← eq]
  cases got with
  | some => exact report_spec (marks.emit_declare_spec _ _ rfl)
  | none =>
    simp only [Option.map_none]
    apply WP.spec_bind (module_placement.flag_spec all node 2#usize)
    rintro _ rfl
    change (if n.slotFlag 2 then _ else _) ⦃ _ ⦄
    cases n.slotFlag 2 with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (external.specifier_spec all node hdr)
      intro source found
      generalize n.externalSpecifier = value at found ⊢
      cases found with
      | none => exact report_spec (marks.emit_type_alias_spec _ _ hdr.span)
      | some => exact (WP.spec_ok _).mpr .none

private theorem quoted_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) :
    quoted x h s ⦃ r => Found r (Full.Declares.quotedName n (Full.CheckCursor.path fs)) ⦄ := by
  rw [quoted, Full.Declares.quotedName]
  apply WP.spec_bind (signatures.parent_spec path 1#usize)
  intro got found
  change ChildView src x got (((Full.CheckCursor.path fs).drop 1).head?.map _) at found
  generalize ((Full.CheckCursor.path fs).drop 1).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key decl present =>
    rw [Option.bind_some]
    apply WP.spec_bind (signatures.has_spec (key := 51#usize) (role := "moduleSpecifier")
      all present rfl)
    rintro _ rfl
    cases decl.hasRole "moduleSpecifier" with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.read_spec (key := 46#usize) (role := "propertyName") all node rfl)
      intro got found
      generalize n.atRole "propertyName" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | @some key v good =>
        simp only [text_eq, good.tag, Std.bind_ok, Option.bind_some]
        cases v.kind == .stringLiteral with
        | false => exact (WP.spec_ok _).mpr .none
        | true => exact report_spec (marks.emit_string_export_spec _ _ good.span)

theorem check_import_clause_check_ready (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_import_clause_check src x h info s ⦃ r => Found r
      (Full.ChoiceImportClauseCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.importClauseIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Declares.clause_steps, check_import_clause_check, Full.Declares.clauseSteps]
  simp only [shape_eq, hdr.tag, Std.bind_ok]
  by_cases a : n.kind = .importClause
  · rw [a]
    change clause src x h info.span ⦃ r => Found r (Full.Declares.clause env n) ⦄
    rw [clause, Full.Declares.clause]
    apply WP.spec_bind (phase_spec all node)
    rintro _ rfl
    cases n.slotToken 1 == some .kwDefer with
    | true => exact deferred_spec all node hdr.span
    | false =>
      cases n.slotToken 1 == some .kwType with
      | true => exact types_spec all node hdr.span env bytes kind
      | false => exact (WP.spec_ok _).mpr .none
  by_cases b : n.kind = .importDeclaration
  · rw [b]
    apply WP.spec_bind (ambient_check.declared_spec (slot := 0#usize) all node (by rw [b]; rfl))
    intro got eq
    change _ ⦃ r => Found r ((Full.Declares.declared (n.childrenAt "modifiers")).map _) ⦄
    rw [← eq]
    cases got with
    | none => exact (WP.spec_ok _).mpr .none
    | some => exact report_spec (marks.emit_declare_spec _ _ rfl)
  by_cases c : n.kind = .importEqualsDeclaration
  · rw [c]
    exact alias_spec all node c hdr
  by_cases d : n.kind = .exportDeclaration
  · rw [d]
    exact exported_spec all node env bytes kind
  by_cases e : n.kind = .exportSpecifier
  · rw [e]
    exact quoted_spec all node path
  · generalize n.kind = k at a b c d e
    cases k <;> first | contradiction | exact (WP.spec_ok _).mpr .none

theorem check_import_clause_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_import_clause_check src x h info s ⦃ r => Found r
      (Full.ChoiceImportClauseCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_import_clause_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.import_clause_check
