import Proofs.TypeScript.Check.FullChoiceFormCheckMarks
import Proofs.TypeScript.Check.FullFormSource
import Proofs.TypeScript.Check.FullAccessorSource
import Proofs.TypeScript.Check.FullPrivateName
import Proofs.TypeScript.Check.FullVariableContext
import Proofs.TypeScript.Check.FullOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.form_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceFormCheck.group

private theorem export_eq (t : Tag) : «export» t = ok (t.view == .exportKeyword) := by
  cases t <;> rfl

private theorem declare_eq (t : Tag) : declare t = ok (t.view == .declareKeyword) := by
  cases t <;> rfl

private theorem object_eq (t : Tag) : object t = ok (t.view == .objectLiteralExpression) := by
  cases t <;> rfl

private theorem type_members_eq (t : Tag) :
    type_members t = ok (t.view == .interfaceDeclaration || t.view == .typeLiteral) := by
  cases t <;> rfl

private theorem empty_eq (t : Tag) : empty t = ok (t.view == .emptyStatement) := by
  cases t <;> rfl

private theorem private_eq (t : Tag) : «private» t = ok (t.view == .privateIdentifier) := by
  cases t <;> rfl

variable {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private abbrev Modified (n : Full.Node) : Prop :=
  (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers"

private theorem modifier_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (slot : Modified n) (i : Usize) :
    modifier x h i ⦃ r => roles.Viewed r (n.childrenAt "modifiers")[i.val]? ⦄ := by
  rw [modifier]
  apply WP.spec_bind (children_spec all node slot i)
  intro got found
  generalize (n.childrenAt "modifiers")[i.val]? = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | some present =>
    apply WP.spec_mono (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    exact .some hdr

private theorem imported_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (slot : Modified n) :
    imported x h ⦃ r => Found r (Full.importModifier n) ⦄ := by
  have at0 := modifier_spec all node slot 0#usize
  have at1 := modifier_spec all node slot 1#usize
  rw [imported, Full.importModifier]
  generalize n.childrenAt "modifiers" = ms at at0 at1 ⊢
  apply WP.spec_bind at0
  intro got found
  cases ms with
  | nil =>
    change roles.Viewed got none at found
    cases found
    exact (WP.spec_ok _).mpr .none
  | cons m rest =>
    change roles.Viewed got (some m) at found
    cases found with
    | some good =>
      cases rest with
      | nil =>
        simp only [export_eq, good.tag, Std.bind_ok]
        cases m.kind == .exportKeyword with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind at1
          intro got found
          change roles.Viewed got none at found
          cases found
          exact report_spec (marks.emit_import_modifier_spec _ _ good.span)
      | cons d tail =>
        simp only [export_eq, good.tag, Std.bind_ok]
        cases m.kind == .exportKeyword with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind at1
          intro got found
          change roles.Viewed got (some d) at found
          cases found
          exact (WP.spec_ok _).mpr .none

private theorem assigned_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (slot : Modified n) :
    assigned x h ⦃ r => Found r (Full.assignmentModifier n) ⦄ := by
  have at0 := modifier_spec all node slot 0#usize
  have at1 := modifier_spec all node slot 1#usize
  have at2 := modifier_spec all node slot 2#usize
  rw [assigned, Full.assignmentModifier]
  generalize n.childrenAt "modifiers" = ms at at0 at1 at2 ⊢
  apply WP.spec_bind at0
  intro got found
  cases ms with
  | nil =>
    change roles.Viewed got none at found
    cases found
    exact (WP.spec_ok _).mpr .none
  | cons m rest =>
    change roles.Viewed got (some m) at found
    cases found with
    | some good =>
      apply WP.spec_bind at2
      intro third seen
      cases rest with
      | nil =>
        change roles.Viewed third none at seen
        cases seen
        apply WP.spec_bind at1
        intro got found
        change roles.Viewed got none at found
        cases found
        simp only [assignable, export_eq, declare_eq, good.tag, Std.bind_ok]
        have word : (do
            let b ← ok (m.kind == .exportKeyword)
            if b then ok true else ok (m.kind == .declareKeyword)) =
              ok (m.kind == .exportKeyword || m.kind == .declareKeyword) := by
          rw [Std.bind_ok]
          cases m.kind == .exportKeyword <;> rfl
        rw [Std.bind_ok] at word
        rw [word, Std.bind_ok]
        cases m.kind == .exportKeyword || m.kind == .declareKeyword with
        | true => exact report_spec (marks.emit_assignment_modifier_spec _ _ good.span)
        | false => exact (WP.spec_ok _).mpr .none
      | cons d tail =>
        cases tail with
        | cons e more =>
          change roles.Viewed third (some e) at seen
          cases seen
          exact (WP.spec_ok _).mpr .none
        | nil =>
          change roles.Viewed third none at seen
          cases seen
          apply WP.spec_bind at1
          intro got found
          change roles.Viewed got (some d) at found
          cases found with
          | some next =>
            simp only [assignable, export_eq, declare_eq, good.tag, next.tag, Std.bind_ok]
            cases m.kind == .exportKeyword with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.false_and]
              exact (WP.spec_ok _).mpr .none
            | true =>
              simp only [↓reduceIte, Std.bind_ok, Bool.true_and]
              cases d.kind == .declareKeyword with
              | true => exact report_spec (marks.emit_assignment_modifier_spec _ _ good.span)
              | false => exact (WP.spec_ok _).mpr .none

private theorem form_owner (n : Full.Node) (k : Full.Kind) :
    Full.accessorForm n (some k) =
      if k == .objectLiteralExpression then Full.objectAccessor n
      else if k == .interfaceDeclaration || k == .typeLiteral then Full.typeAccessor n
      else none := by
  cases k <;> rfl

private theorem accessor_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (on : n.kind.accessor = true) (path : (projection src x).Path s fs) :
    accessor x h s ⦃ r => Found r (Full.accessorForm n
      ((Full.CheckCursor.path fs).head?.map (·.parent.kind))) ⦄ := by
  rw [accessor]
  apply WP.spec_bind (signatures.parent_spec path 0#usize)
  intro got found
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  have same : (Full.CheckCursor.path fs).head?.map (·.parent.kind) =
      ((Full.CheckCursor.path fs).head?.map Full.Ancestor.parent).map Full.Node.kind := by
    rw [Option.map_map]
    rfl
  rw [same]
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k outer present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    rw [Option.map_some, form_owner]
    simp only [object_eq, type_members_eq, hdr.tag, Std.bind_ok]
    cases outer.kind == .objectLiteralExpression with
    | true =>
      simp only [↓reduceIte, Full.objectAccessor]
      apply WP.spec_bind (keyword_spec all node (accessor_check.layout on).2.2)
      intro got eq
      generalize (n.childrenAt "modifiers").find? _ = value at eq ⊢
      cases got with
      | none =>
        cases value with
        | none => exact (WP.spec_ok _).mpr .none
        | some => cases eq
      | some span =>
        cases value with
        | none => cases eq
        | some m => exact report_spec (marks.emit_object_accessor_spec _ _ (Option.some.inj eq))
    | false =>
      cases outer.kind == .interfaceDeclaration || outer.kind == .typeLiteral with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, Full.typeAccessor]
        apply WP.spec_bind (accessor_check.abstract_member_spec all node on)
        rintro _ rfl
        cases n.hasModifier .abstractKeyword with
        | true => exact (WP.spec_ok _).mpr .none
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (roles.read_spec (key := 21#usize) (role := "body") all node rfl)
          intro got found
          generalize n.atRole "body" = value at found ⊢
          cases found with
          | none => exact (WP.spec_ok _).mpr .none
          | some good => exact report_spec (marks.emit_type_accessor_spec _ _ good.span)

private theorem only_eq (path : List Full.Ancestor) :
    Full.onlyStatement path = Full.ResourceCheck.single path := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
    rw [Full.onlyStatement, List.find?_cons, Full.ResourceCheck.single, bne]
    cases a.parent.kind == .labeledStatement with
    | true => exact ih
    | false => rfl

private theorem type_declaration_spec {src : Source} (all : Complete src x)
    (node : At src x h n) (path : (projection src x).Path s fs) :
    type_declaration x h s ⦃ r => Found r
      (Full.unblockedType n (Full.CheckCursor.path fs)) ⦄ := by
  rw [type_declaration, Full.unblockedType, only_eq]
  apply WP.spec_bind (variable_context.single_spec all path)
  rintro _ rfl
  cases Full.ResourceCheck.single (Full.CheckCursor.path fs) with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | some good => exact report_spec (marks.emit_unblocked_type_spec _ _ good.span)

private theorem branch_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    branch x h ⦃ r => Found r (Full.emptyBranch n) ⦄ := by
  rw [branch, Full.emptyBranch]
  apply WP.spec_bind (roles.read_spec (key := 32#usize) (role := "thenStatement") all node rfl)
  intro got found
  generalize n.atRole "thenStatement" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info v good =>
    simp only [empty_eq, good.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some]
    cases v.kind == .emptyStatement with
    | false => exact (WP.spec_ok _).mpr .none
    | true => exact report_spec (marks.emit_empty_branch_spec _ _ good.span)

private theorem property_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    property x h ⦃ r => Found r (Full.privateProperty n) ⦄ := by
  rw [property, Full.privateProperty]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info v good =>
    simp only [private_eq, good.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some]
    cases v.kind == .privateIdentifier with
    | false => exact (WP.spec_ok _).mpr .none
    | true => exact report_spec (marks.emit_private_property_spec _ _ good.span)

private theorem method_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {span : text.Span} (eq : specSpan span = n.span) :
    method x h s span ⦃ r => Found r
      (Full.privateMethod n (Full.CheckCursor.path fs)) ⦄ := by
  rw [method, Full.privateMethod]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info v good =>
    simp only [private_eq, good.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some]
    cases v.kind == .privateIdentifier with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (private_check.inside_class_spec all path)
      intro got eq
      change got = (Full.CheckCursor.path fs).any (·.parent.kind.classLike) at eq
      subst eq
      cases (Full.CheckCursor.path fs).any (·.parent.kind.classLike) with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_private_method_spec _ _ eq)

variable {src : Slice U8}

private theorem head_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (on : n.kind = .arrowFunction) :
    head x h ⦃ r => r.map UScalar.val = Full.arrowHead n ⦄ := by
  rw [head, Full.arrowHead]
  apply WP.spec_bind (roles.read_spec (key := 6#usize) (role := "type") all node rfl)
  intro got found
  generalize n.atRole "type" = value at found ⊢
  cases found with
  | some good => exact (WP.spec_ok _).mpr (congrArg some (congrArg Span.stop good.span))
  | none =>
    apply WP.spec_bind (many_spec (k := 2#usize) (role := "parameters") all node
      (by rw [on]; rfl))
    rintro _ ⟨m, ys, rfl, eq, _, shape, _, _⟩
    rw [eq]
    exact (WP.spec_ok _).mpr (congrArg some (congrArg Span.stop shape))

private theorem arrow_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (on : n.kind = .arrowFunction) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    arrow src x h ⦃ r => Found r (Full.arrowLine env n) ⦄ := by
  rw [arrow, Full.arrowLine]
  apply WP.spec_bind (head_spec all node on)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr .none
  | some pos =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    apply WP.spec_bind (broken_spec src x pos env bytes kind)
    rintro _ rfl
    cases Full.breakBefore env pos.val with
    | none => exact (WP.spec_ok _).mpr .none
    | some b =>
      cases b with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        simp only [Option.getD_some, ↓reduceIte]
        apply WP.spec_bind (roles.read_spec (key := 22#usize) (role := "equalsGreaterThanToken")
          all node rfl)
        intro got found
        generalize n.atRole "equalsGreaterThanToken" = value at found ⊢
        cases found with
        | none => exact (WP.spec_ok _).mpr .none
        | some good => exact report_spec (marks.emit_arrow_line_break_spec _ _ good.span)

private theorem caught_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    caught src x h ⦃ r => Found r (Full.catchInitializer env n) ⦄ := by
  rw [caught, Full.catchInitializer]
  apply WP.spec_bind (roles.first_spec (key := 43#usize) (role := "variableDeclaration")
    all node rfl)
  intro got found
  generalize n.atRole "variableDeclaration" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k v present =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    apply WP.spec_bind (signatures.has_spec (key := 6#usize) (role := "type") all present rfl)
    rintro _ rfl
    cases v.hasRole "type" with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.read_spec (key := 7#usize) (role := "initializer")
        all present rfl)
      intro got found
      generalize v.atRole "initializer" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | @some init e good =>
        apply WP.spec_bind (operand.token_at_spec src x init.span.start env bytes kind)
        intro word eq
        have start : init.span.start.val = e.span.start := congrArg Span.start good.span
        rw [start] at eq
        change _ = env.firstToken e at eq
        rw [Option.bind_some]
        rw [← eq]
        cases word with
        | none => exact (WP.spec_ok _).mpr .none
        | some mark => exact report_spec (marks.emit_catch_initializer_spec _ _ rfl)

private theorem class_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (slot : Modified n) {span : text.Span}
    (at_ : specSpan span = n.span) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    «class» src x h span ⦃ r => Found r (Full.unnamedClass env n) ⦄ := by
  rw [«class», Full.unnamedClass]
  apply WP.spec_bind (signatures.has_spec (key := 4#usize) (role := "name") all node rfl)
  rintro _ rfl
  cases n.hasRole "name" with
  | true => exact (WP.spec_ok _).mpr .none
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, exported]
    apply WP.spec_bind (exported_loop_spec all node slot 0#usize)
    intro got eq
    change got = n.hasModifier .defaultKeyword at eq
    rw [← eq]
    cases got with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (operand.token_at_spec src x span.start env bytes kind)
      intro word eq
      have start : span.start.val = n.span.start := congrArg Span.start at_
      rw [start] at eq
      change _ = env.firstToken n at eq
      rw [← eq]
      cases word with
      | none => exact (WP.spec_ok _).mpr .none
      | some mark => exact report_spec (marks.emit_unnamed_class_spec _ _ rfl)

private theorem assertion_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    assertion src x h ⦃ r => Found r (Full.constantAssertion env n) ⦄ := by
  rw [assertion, Full.constantAssertion]
  apply WP.spec_bind (roles.first_spec (key := 6#usize) (role := "type") all node rfl)
  intro got found
  generalize n.atRole "type" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k t present =>
    simp only [Option.bind_eq_bind, Option.bind_some, bytes]
    apply WP.spec_bind (constant_type_spec all present)
    rintro _ rfl
    cases Full.constantType (specSource src) t with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression")
        all node rfl)
      intro got found
      generalize n.atRole "expression" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | @some e v inner =>
        apply WP.spec_bind (operand_allowed_spec all inner)
        intro got eq
        simp only [Option.bind_some, guard, ← eq]
        cases got with
        | true => exact (WP.spec_ok _).mpr .none
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (operand.span_spec src all inner env bytes kind)
          intro got eq
          rw [← eq]
          cases got with
          | none => exact (WP.spec_ok _).mpr .none
          | some span => exact report_spec (marks.emit_const_assertion_spec _ _ rfl)

private def routed (env : Full.CheckEnv) (n : Full.Node) (path : List Full.Ancestor) :
    Form → Full.FormAnswer
  | .Import => Full.importModifier n
  | .Assignment => Full.assignmentModifier n
  | .Accessor => Full.accessorForm n (path.head?.map (·.parent.kind))
  | .Type => Full.unblockedType n path
  | .Arrow => Full.arrowLine env n
  | .If => Full.emptyBranch n
  | .Catch => Full.catchInitializer env n
  | .Class => Full.unnamedClass env n
  | .Assertion => Full.constantAssertion env n
  | .Property => Full.privateProperty n
  | .Method => Full.privateMethod n path
  | .Other => none

private def Fits (k : Full.Kind) : Form → Prop
  | .Import | .Assignment | .Class =>
    (k.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers"
  | .Accessor => k.accessor = true
  | .Arrow => k = .arrowFunction
  | _ => True

private def shape : Full.Kind → Form
  | .importDeclaration => .Import
  | .exportAssignment => .Assignment
  | .getAccessor | .setAccessor => .Accessor
  | .interfaceDeclaration | .typeAliasDeclaration => .Type
  | .arrowFunction => .Arrow
  | .ifStatement => .If
  | .catchClause => .Catch
  | .classDeclaration => .Class
  | .asExpression | .typeAssertionExpression => .Assertion
  | .propertySignature => .Property
  | .methodSignature => .Method
  | _ => .Other

private theorem form_eq (t : Tag) : form t = ok (shape t.view) := by
  cases t <;> simp only [form, expression_form, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    rfl

private theorem shape_fits (k : Full.Kind) : Fits k (shape k) := by
  cases k <;> first | exact trivial | rfl

private theorem issue_eq (env : Full.CheckEnv) (n : Full.Node) (path : List Full.Ancestor) :
    Full.formIssue env ⟨n, path⟩ = routed env n path (shape n.kind) := by
  rw [Full.formIssue]
  cases n.kind <;> rfl

theorem check_form_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_form_check src x h info s ⦃ r => Found r
      (Full.ChoiceFormCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.formIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_form_check, issue_eq]
  simp only [form_eq, hdr.tag, Std.bind_ok]
  have fits := shape_fits n.kind
  generalize shape n.kind = f at fits ⊢
  cases f with
  | Import => exact imported_spec all incoming fits
  | Assignment => exact assigned_spec all incoming fits
  | Accessor => exact accessor_spec all incoming fits path
  | «Type» => exact type_declaration_spec all incoming path
  | Arrow => exact arrow_spec all incoming fits env bytes kind
  | If => exact branch_spec all incoming
  | Catch => exact caught_spec all incoming env bytes kind
  | Class => exact class_spec all incoming fits hdr.span env bytes kind
  | Assertion => exact assertion_spec all incoming env bytes kind
  | Property => exact property_spec all incoming
  | Method => exact method_spec all incoming path hdr.span
  | Other => exact (WP.spec_ok _).mpr .none

theorem check_form_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_form_check src x h info s ⦃ r => Found r
      (Full.ChoiceFormCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_form_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.form_check
