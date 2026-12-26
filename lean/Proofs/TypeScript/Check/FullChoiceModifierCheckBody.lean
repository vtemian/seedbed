import Proofs.TypeScript.Check.FullChoiceModifierCheckMarks
import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullVariableList
import Spec.TypeScript.Full.CheckResourceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.modifier_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)
open modifiers

private abbrev Found := Reports Full.ChoiceModifierCheck.group

private theorem visible_spec (s : Seen) (hidden : Bool) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    visible s hidden span ⦃ r => Found r (Full.Modifiers.visible s.view hidden at_) ⦄ := by
  have shown := report_spec (marks.emit_visibility_spec span at_ eq)
  have order := report_spec (marks.emit_order_spec span at_ eq)
  have conflict := report_spec (marks.emit_conflict_spec span at_ eq)
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [visible, Full.Modifiers.visible]
  cases a with
  | true => exact shown
  | false => cases b with
  | true => exact shown
  | false => cases c with
  | true => exact shown
  | false => cases k with
  | some => exact order
  | none => cases l with
  | some => exact order
  | none => cases d with
  | true => exact order
  | false => cases e with
  | true => exact order
  | false => cases m with
  | some => exact order
  | none => cases j with
  | false => exact (WP.spec_ok _).mpr .none
  | true => cases hidden with
  | true => exact conflict
  | false => exact order

private theorem override_spec (s : Seen) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_override s span ⦃ r => Found r (Full.Modifiers.overrides s.view at_) ⦄ := by
  have again := report_spec (marks.emit_duplicate_spec span at_ eq)
  have order := report_spec (marks.emit_order_spec span at_ eq)
  have conflict := report_spec (marks.emit_conflict_spec span at_ eq)
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [after_override, Full.Modifiers.overrides]
  cases k with
  | some => exact again
  | none => cases i with
  | true => exact conflict
  | false => cases e with
  | true => exact order
  | false => cases d with
  | true => exact order
  | false => cases m with
  | some => exact order
  | none => exact (WP.spec_ok _).mpr .none

private theorem static_spec (s : Seen) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_static s span ⦃ r => Found r (Full.Modifiers.statics s.view at_) ⦄ := by
  have again := report_spec (marks.emit_duplicate_spec span at_ eq)
  have order := report_spec (marks.emit_order_spec span at_ eq)
  have conflict := report_spec (marks.emit_conflict_spec span at_ eq)
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [after_static, Full.Modifiers.statics]
  cases l with
  | some => exact again
  | none => cases e with
  | true => exact order
  | false => cases m with
  | some => exact order
  | none => cases d with
  | true => exact order
  | false => cases j with
  | true => exact conflict
  | false => cases k with
  | some => exact order
  | none => exact (WP.spec_ok _).mpr .none

private theorem field_spec (repeated conflict : Bool) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_field repeated conflict span ⦃ r => Found r
      (Full.Modifiers.field repeated conflict at_) ⦄ := by
  rw [after_field, Full.Modifiers.field]
  cases repeated with
  | true => exact report_spec (marks.emit_duplicate_spec span at_ eq)
  | false => cases conflict with
  | true => exact report_spec (marks.emit_conflict_spec span at_ eq)
  | false => exact (WP.spec_ok _).mpr .none

private theorem export_spec (s : Seen) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_export s span ⦃ r => Found r (Full.Modifiers.exports s.view at_) ⦄ := by
  have order := report_spec (marks.emit_order_spec span at_ eq)
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [after_export, Full.Modifiers.exports]
  cases f with
  | true => exact report_spec (marks.emit_duplicate_spec span at_ eq)
  | false => cases i with
  | true => exact order
  | false => cases j with
  | true => exact order
  | false => cases m with
  | some => exact order
  | none => exact (WP.spec_ok _).mpr .none

private theorem declare_spec (s : Seen) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_declare s span ⦃ r => Found r (Full.Modifiers.declares s.view at_) ⦄ := by
  have ambient := report_spec (marks.emit_async_ambient_spec span at_ eq)
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [after_declare, Full.Modifiers.declares]
  cases i with
  | true => exact report_spec (marks.emit_duplicate_spec span at_ eq)
  | false => cases m with
  | some => exact ambient
  | none => cases k with
  | some => exact ambient
  | none => cases d with
  | true => exact report_spec (marks.emit_conflict_spec span at_ eq)
  | false => exact (WP.spec_ok _).mpr .none

private theorem abstract_spec (s : Seen) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_abstract s span ⦃ r => Found r (Full.Modifiers.abstracts s.view at_) ⦄ := by
  have order := report_spec (marks.emit_order_spec span at_ eq)
  have conflict := report_spec (marks.emit_conflict_spec span at_ eq)
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [after_abstract, Full.Modifiers.abstracts]
  cases j with
  | true => exact report_spec (marks.emit_duplicate_spec span at_ eq)
  | false => cases l with
  | some => exact conflict
  | none => cases b with
  | true => exact conflict
  | false => cases m with
  | some prior => exact report_spec (marks.emit_conflict_spec prior _ rfl)
  | none => cases k with
  | some => exact order
  | none => cases d with
  | true => exact order
  | false => exact (WP.spec_ok _).mpr .none

private theorem async_spec (s : Seen) {span : text.Span} {at_ : Span}
    (eq : specSpan span = at_) :
    after_async s span ⦃ r => Found r (Full.Modifiers.asyncs s.view at_) ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [after_async, Full.Modifiers.asyncs]
  cases m with
  | some => exact report_spec (marks.emit_duplicate_spec span at_ eq)
  | none => cases i with
  | true => exact report_spec (marks.emit_async_ambient_spec span at_ eq)
  | false => cases j with
  | true => exact report_spec (marks.emit_conflict_spec span at_ eq)
  | false => exact (WP.spec_ok _).mpr .none

private theorem pair_spec (s : Seen) {w : modifiers.Word} {k : Full.Kind} (names : Names w k)
    {span : text.Span} {at_ : Span} (eq : specSpan span = at_) :
    pair s w span ⦃ r => Found r (Full.Modifiers.pair s.view k at_) ⦄ := by
  cases names with
  | other off =>
    rw [pair.eq_def]
    cases k <;> first | exact (WP.spec_ok _).mpr .none | cases off
  | word same =>
    cases w <;> cases same <;> rw [pair.eq_def]
    case word.Public.refl => exact visible_spec s false eq
    case word.Protected.refl => exact visible_spec s false eq
    case word.Private.refl => exact visible_spec s true eq
    case word.Override.refl => exact override_spec s eq
    case word.Static.refl => exact static_spec s eq
    case word.Accessor.refl =>
      dsimp only
      have last := field_spec s.accessor (s.readonly || s.declare) eq
      change (do
        let b ← if s.readonly then ok true else ok s.declare
        after_field s.accessor b span) ⦃ r => Found r (Full.Modifiers.field s.accessor
          (s.readonly || s.declare) at_) ⦄
      generalize s.readonly = b at last ⊢
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;> exact last
    case word.Readonly.refl => exact field_spec s.readonly s.accessor eq
    case word.Export.refl => exact export_spec s eq
    case word.Default.refl =>
      change (if s.export then ok none else do
        let i ← marks.emit_order span
        ok (some i)) ⦃ r => Found r (if s.export then none else _) ⦄
      cases s.export with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_order_spec span at_ eq)
    case word.Declare.refl => exact declare_spec s eq
    case word.Abstract.refl => exact abstract_spec s eq
    case word.Async.refl => exact async_spec s eq
    all_goals exact (WP.spec_ok _).mpr .none

def Owner.view (o : Owner) : Full.Modifiers.Owner where
  inNamespace := o.in_namespace
  ambient := o.ambient
  parameter := o.parameter
  misplaced := o.misplaced_abstract
  hidden := o.private_name

private theorem named_spec (o : Owner) {w : modifiers.Word} {k : Full.Kind} (names : Names w k)
    {span : text.Span} {at_ : Span} (eq : specSpan span = at_) :
    named o w span ⦃ r => Found r (Full.Modifiers.named o.view k at_) ⦄ := by
  have shown := report_spec (marks.emit_private_visibility_spec span at_ eq)
  have bad := report_spec (marks.emit_private_modifier_spec span at_ eq)
  obtain ⟨a, b, c, d, e⟩ := o
  rw [named.eq_def, Full.Modifiers.named]
  cases e with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    cases names with
    | other off =>
      rw [Full.Kind.visibility, listed_off off (j := .publicKeyword) rfl,
        listed_off off (j := .privateKeyword) rfl, listed_off off (j := .protectedKeyword) rfl,
        listed_off off (j := .declareKeyword) rfl, listed_off off (j := .abstractKeyword) rfl]
      exact (WP.spec_ok _).mpr .none
    | word same =>
      cases w <;> cases same <;> first
        | exact shown
        | exact bad
        | exact (WP.spec_ok _).mpr .none

private theorem owned_spec (o : Owner) {w : modifiers.Word} {k : Full.Kind} (names : Names w k)
    {span : text.Span} {at_ : Span} (eq : specSpan span = at_) :
    owned o w span ⦃ r => Found r (Full.Modifiers.owned o.view k at_) ⦄ := by
  have last := named_spec o names eq
  have a := report_spec (marks.emit_namespace_default_spec span at_ eq)
  have b := report_spec (marks.emit_async_ambient_spec span at_ eq)
  have c := report_spec (marks.emit_parameter_spec span at_ eq)
  have d := report_spec (marks.emit_abstract_owner_spec span at_ eq)
  obtain ⟨p, q, r, s, t⟩ := o
  rw [owned.eq_def, Full.Modifiers.owned]
  cases names with
  | other off =>
    have no : [Full.Kind.staticKeyword, .exportKeyword, .declareKeyword, .asyncKeyword].contains k
        = false := by
      simp only [List.contains_cons, List.contains_nil,
        listed_off off (j := .staticKeyword) rfl, listed_off off (j := .exportKeyword) rfl,
        listed_off off (j := .declareKeyword) rfl, listed_off off (j := .asyncKeyword) rfl,
        Bool.or_false]
    rw [no, listed_off off (j := .defaultKeyword) rfl, listed_off off (j := .asyncKeyword) rfl,
      listed_off off (j := .abstractKeyword) rfl, Bool.and_false]
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    cases r <;> exact last
  | word same =>
    cases w <;> cases same <;> cases p <;> cases q <;> cases r <;> cases s <;>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact last | exact a | exact b | exact c | exact d

private theorem constructor_eq (t : Tag) : constructor t = ok (t.view == .«constructor») := by
  cases t <;> rfl

private theorem suspends_eq (t : Tag) : suspends t = ok (Full.Modifiers.suspends t.view) := by
  cases t <;> rfl

private theorem finish_spec (t : Tag) (s : Seen) :
    finish t s ⦃ r => Found r (Full.Modifiers.finish t.view s.view) ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m⟩ := s
  rw [finish, Full.Modifiers.finish]
  simp only [constructor_eq, suspends_eq, Std.bind_ok]
  cases t.view == .«constructor» with
  | true =>
    cases l with
    | some span => exact report_spec (marks.emit_constructor_spec span _ rfl)
    | none => cases k with
    | some span => exact report_spec (marks.emit_constructor_spec span _ rfl)
    | none => cases m with
    | some span => exact report_spec (marks.emit_constructor_spec span _ rfl)
    | none => exact (WP.spec_ok _).mpr .none
  | false =>
    cases Full.Modifiers.suspends t.view with
    | true => exact (WP.spec_ok _).mpr .none
    | false => cases m with
    | some span => exact report_spec (marks.emit_async_owner_spec span _ rfl)
    | none => exact (WP.spec_ok _).mpr .none

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private def scanLoop (x : SourceFile) (h : Handle) (slot : Usize) (t : Tag) (o : Owner) :
    ListLoop Seen (Option Issue) where
  run i st := scan_loop i x h slot t o st
  done _ st := finish t st
  body i st k := do
    let found ← header x k
    match found with
    | none => finish t st
    | some info =>
      let w ← word info.tag
      let first ← pair st w info.span
      match first with
      | none =>
        let second ← owned o w info.span
        match second with
        | none =>
          let next ← add st w info.span
          let j ← i + 1#usize
          scan_loop j x h slot t o next
        | some _ => ok second
      | some _ => ok first

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) (t : Tag) (o : Owner) :
    (scanLoop x h slot t o).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [scan_loop]
  rfl

private theorem scan_spec (all : Complete src x) (node : At src x h n) {slot : Usize}
    (pos : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "modifiers") (t : Tag)
    (kind : t.view = n.kind) (o : Owner) (parent : Full.Node) (outer : List Full.Ancestor)
    (same : o.view = Full.Modifiers.ownerOf n parent outer) :
    scan x h slot t o ⦃ r => Found r
      (Full.Modifiers.scan n parent outer [] (n.childrenAt "modifiers")) ⦄ := by
  rw [scan]
  apply WP.spec_bind empty_spec
  intro start fresh
  let goal := Full.Modifiers.scan n parent outer [] (n.childrenAt "modifiers")
  refine ListLoop.correct (scanLoop x h slot t o) all node pos (unroll x h slot t o)
    (fun _ st ps => ∃ xs, st.view = Full.Modifiers.collect xs ∧
      Full.Modifiers.scan n parent outer xs ps = goal)
    (fun r => Found r goal) ?_ ?_ 0#usize start ⟨[], fresh, rfl⟩
  · rintro i st ⟨xs, eq, whole⟩
    rw [Full.Modifiers.scan_nil, ← eq, ← kind] at whole
    rw [← whole]
    exact finish_spec t st
  · rintro i st k v vs ⟨xs, eq, whole⟩ present room again
    simp only [scanLoop]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (word_spec info.tag)
    intro w names
    rw [hdr.tag] at names
    have first := pair_spec st names hdr.span
    have second := owned_spec o names hdr.span
    have updated := add_spec eq names hdr.span
    by_cases on : v.kind = .decorator
    · rw [Full.Modifiers.scan_skip _ _ _ _ _ _ on] at whole
      rw [on] at names
      cases names with
      | other off => cases off
      | word named =>
        cases w <;> cases named
        rw [show pair st .Decorator info.span = ok none by rw [pair.eq_def]]
        have silent : owned o .Decorator info.span = ok none := by
          obtain ⟨p, q, r, s, t⟩ := o
          rw [owned.eq_def, named.eq_def]
          cases r <;> cases t <;>
            simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [silent]
        simp only [Std.bind_ok]
        rw [show add st .Decorator info.span = ok st by rw [add.eq_def]]
        simp only [Std.bind_ok]
        step as ⟨j, move⟩
        exact again j st move ⟨xs, eq, whole⟩
    · rw [Full.Modifiers.scan_cons _ _ _ _ _ _ on, ← eq, ← same] at whole
      apply WP.spec_bind first
      intro a found
      generalize Full.Modifiers.pair st.view v.kind v.span = p at found whole
      cases found with
      | hit mem at_ =>
        rw [← whole]
        exact (WP.spec_ok _).mpr (.hit mem at_)
      | none =>
        rw [Option.none_or] at whole
        apply WP.spec_bind second
        intro b found
        generalize Full.Modifiers.owned o.view v.kind v.span = q at found whole
        cases found with
        | hit mem at_ =>
          rw [← whole]
          exact (WP.spec_ok _).mpr (.hit mem at_)
        | none =>
          rw [Option.none_or] at whole
          apply WP.spec_bind updated
          intro next fresh
          step as ⟨j, move⟩
          exact again j next move ⟨v :: xs, fresh, whole⟩

private theorem keyword_eq (t : Tag) : keyword t = ok (t.view != .decorator) := by
  cases t <;> simp only [keyword, Std.bind_ok] <;> rfl

private def finder (x : SourceFile) (h : Handle) (slot : Usize) : Finder Header where
  run i := first_word_loop i x h slot
  test _ info := keyword info.tag
  out info := info

private theorem find_unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (finder x h slot).Unroll x h slot := by
  intro i
  simp only [finder]
  rw [first_word_loop]
  refine congrArg (Bind.bind (m := Result) _) (funext fun o => ?_)
  cases o with
  | none => rfl
  | some entry =>
    refine congrArg (Bind.bind (m := Result) _) (funext fun got => ?_)
    cases got <;> rfl

private theorem first_word_spec (all : Complete src x) (node : At src x h n) {slot : Usize}
    (pos : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "modifiers") :
    first_word x h slot ⦃ r => roles.Viewed r
      ((n.childrenAt "modifiers").find? (·.kind != .decorator)) ⦄ := by
  apply WP.spec_mono (Finder.spec (finder x h slot) all node pos (find_unroll x h slot)
    (·.kind != .decorator) (by
      intro k v info _ good
      simp only [finder, keyword_eq, good.tag]
      exact (WP.spec_ok _).mpr rfl) 0#usize)
  rintro _ ⟨got, rfl, seen⟩
  have same : got.map (finder x h slot).out = got := by cases got <;> rfl
  rw [same]
  exact seen

private theorem awaits_eq (t : Tag) : awaits t = ok (t.view == .awaitKeyword) := by
  cases t <;> rfl

private theorem asynchronous_eq (t : Tag) : asynchronous t = ok (t.view == .asyncKeyword) := by
  cases t <;> rfl

private theorem abstract_word_eq (t : Tag) :
    abstract_word t = ok (t.view == .abstractKeyword) := by
  cases t <;> rfl

private theorem constant_eq (t : Tag) : constant t = ok (t.view == .constKeyword) := by
  cases t <;> rfl

private theorem never_eq (t : Tag) : never t = ok (Full.Modifiers.never t.view) := by
  cases t <;> rfl

private theorem local_eq (t : Tag) : «local» t = ok (Full.Modifiers.local_ t.view) := by
  cases t <;> rfl

private theorem variable_eq (t : Tag) : «variable» t = ok (t.view == .variableStatement) := by
  cases t <;> rfl

private theorem function_eq (t : Tag) : function t = ok (t.view == .functionDeclaration) := by
  cases t <;> rfl

private theorem constructible_eq (t : Tag) :
    constructible t = ok (Full.Modifiers.constructible t.view) := by
  cases t <;> rfl

private theorem enumeration_eq (t : Tag) :
    enumeration t = ok (t.view == .enumDeclaration) := by
  cases t <;> rfl

private theorem module_scope_eq (t : Tag) :
    module_scope t = ok (!(t.view != .sourceFile && t.view != .moduleBlock)) := by
  cases t <;> rfl

private theorem generic_eq (t : Tag) : generic t = ok (t.view == .typeParameter) := by
  cases t <;> rfl

private theorem parameter_eq (t : Tag) : parameter t = ok (t.view == .parameter) := by
  cases t <;> rfl

private theorem abstract_member_eq (t : Tag) :
    abstract_member t = ok (Full.Modifiers.abstractMember t.view) := by
  cases t <;> rfl

private theorem class_eq (t : Tag) : «class» t = ok (t.view == .classDeclaration) := by
  cases t <;> rfl

private theorem private_identifier_eq (t : Tag) :
    private_identifier t = ok (t.view == .privateIdentifier) := by
  cases t <;> rfl

private theorem waits_eq {info : Header} (hdr : HeaderRel info n) :
    variable_context.waits info = ok (n.flags.declarationKind == some .awaitUsing) := by
  rw [variable_context.waits, ← variable_list.kind_eq hdr]
  cases info.flags.declaration with
  | none => rfl
  | some kind => cases kind <;> rfl

private theorem waiting_spec (all : Complete src x) (node : At src x h n) {info : Header}
    {first : Full.Node} (hdr : HeaderRel info first) :
    waiting x h info.tag ⦃ r => r = Full.Modifiers.waiting n first.kind ⦄ := by
  rw [waiting, Full.Modifiers.waiting]
  simp only [awaits_eq, hdr.tag, Std.bind_ok]
  cases first.kind == .awaitKeyword with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 30#usize) (role := "declarationList")
      all node rfl)
    intro got found
    generalize n.atRole "declarationList" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some good =>
      simp only [waits_eq good]
      exact (WP.spec_ok _).mpr rfl

private theorem forbidden_spec (all : Complete src x) (node : At src x h n) {info word : Header}
    (hdr : HeaderRel info n) {first : Full.Node} (good : HeaderRel word first) (nested : Bool) :
    forbidden x h info.tag word.tag nested ⦃ r => r =
      Full.Modifiers.forbidden n first.kind nested ⦄ := by
  rw [forbidden, Full.Modifiers.forbidden]
  simp only [never_eq, variable_eq, local_eq, function_eq, asynchronous_eq, constructible_eq,
    abstract_word_eq, enumeration_eq, constant_eq, hdr.tag, good.tag, Std.bind_ok, bne]
  cases Full.Modifiers.never n.kind with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  cases nested with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
  cases n.kind == .variableStatement with
  | true =>
    apply WP.spec_bind (waiting_spec all node good)
    rintro _ rfl
    cases Full.Modifiers.waiting n first.kind <;> exact (WP.spec_ok _).mpr rfl
  | false =>
    cases Full.Modifiers.local_ n.kind <;> cases n.kind == .functionDeclaration <;>
      cases first.kind == .asyncKeyword <;> cases Full.Modifiers.constructible n.kind <;>
      cases first.kind == .abstractKeyword <;> cases n.kind == .enumDeclaration <;>
      cases first.kind == .constKeyword <;> exact (WP.spec_ok _).mpr rfl

private theorem abstract_class_spec (all : Complete src x) (node : At src x h n) {info : Header}
    (hdr : HeaderRel info n) :
    abstract_class x h info.tag ⦃ r => r =
      (n.kind == .classDeclaration && n.hasModifier .abstractKeyword) ⦄ := by
  rw [abstract_class]
  simp only [class_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .classDeclaration with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (collect_spec all node)
    intro seen eq
    apply (WP.spec_ok _).mpr
    exact (congrArg Full.Modifiers.Seen.isAbstract eq).trans (has_reverse _ _)

private theorem private_name_spec (all : Complete src x) (node : At src x h n) :
    private_name x h ⦃ r => r = Full.Modifiers.hiddenName n ⦄ := by
  rw [private_name, Full.Modifiers.hiddenName]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | some good =>
    simp only [private_identifier_eq, good.tag]
    exact (WP.spec_ok _).mpr rfl

private theorem pick (a b : Bool) :
    (if a then ok (decide (b = false)) else ok false : Result Bool) = ok (a && !b) := by
  cases a <;> cases b <;> rfl

private theorem inspect_spec (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {slot : Usize}
    (pos : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "modifiers") {info : Header}
    (hdr : HeaderRel info n) (on : n.kind ≠ .typeParameter) :
    inspect x h slot info s ⦃ r => Found r
      (Full.Modifiers.steps n (Full.CheckCursor.path fs)) ⦄ := by
  rw [inspect]
  have near := signatures.parent_spec path 0#usize
  have inner := in_namespace_spec all path 1#usize
  change _ ⦃ r => ChildView _ x r ((Full.CheckCursor.path fs).head?.map _) ⦄ at near
  change _ ⦃ r => r = Full.Modifiers.namespaceOwner ((Full.CheckCursor.path fs).drop 1) ⦄ at inner
  generalize Full.CheckCursor.path fs = up at near inner ⊢
  apply WP.spec_bind (first_word_spec all node pos)
  intro got found
  have shape (a : Full.Ancestor) (outer : List Full.Ancestor) :
      Full.Modifiers.steps n (a :: outer) = Full.Modifiers.inspect n a.parent outer := by
    rw [Full.Modifiers.steps, beq_eq_false_iff_ne.mpr on]
    rfl
  cases up with
  | nil =>
    obtain ⟨_, eq, rel⟩ := parser.file.result_of_spec near
    cases rel
    rw [Full.Modifiers.steps]
    cases got with
    | none => exact (WP.spec_ok _).mpr .none
    | some first =>
      simp only [eq, Std.bind_ok]
      exact (WP.spec_ok _).mpr .none
  | cons a outer =>
    rw [shape, Full.Modifiers.inspect]
    generalize (n.childrenAt "modifiers").find? (·.kind != .decorator) = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some word first good =>
      apply WP.spec_bind near
      intro above rel
      cases rel with
      | some present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨outside, rfl, seen⟩
        simp only [module_scope_eq, seen.tag, Std.bind_ok, Bool.not_eq_true]
        have test := forbidden_spec all node hdr good
          (a.parent.kind != .sourceFile && a.parent.kind != .moduleBlock)
        have flip : (decide ((!(a.parent.kind != .sourceFile &&
            a.parent.kind != .moduleBlock)) = false)) =
            (a.parent.kind != .sourceFile && a.parent.kind != .moduleBlock) := by
          cases (a.parent.kind != .sourceFile && a.parent.kind != .moduleBlock) <;> rfl
        rw [flip]
        apply WP.spec_bind test
        rintro _ rfl
        cases Full.Modifiers.forbidden n first.kind _ with
        | true => exact report_spec (marks.emit_illegal_spec _ _ good.span)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind inner
          rintro _ rfl
          simp only [parameter_eq, abstract_member_eq, hdr.tag, Std.bind_ok]
          obtain ⟨_, whole, rfl⟩ := parser.file.result_of_spec
            (abstract_class_spec all present seen)
          obtain ⟨_, hidden, rfl⟩ := parser.file.result_of_spec (private_name_spec all node)
          simp only [whole, hidden, Std.bind_ok]
          rw [pick, Std.bind_ok]
          have ambient : outside.flags.ambient = a.parent.flags.ambient :=
            signatures.ambient_eq seen
          have last := scan_spec all node pos info.tag hdr.tag
            ⟨Full.Modifiers.namespaceOwner outer, outside.flags.ambient, n.kind == .parameter,
              Full.Modifiers.abstractMember n.kind && !(a.parent.kind == .classDeclaration &&
                a.parent.hasModifier .abstractKeyword), Full.Modifiers.hiddenName n⟩
            a.parent outer (by rw [Owner.view, ambient]; rfl)
          exact last

theorem check_modifier_check_ready {bytes : Slice U8} (all : Complete src x)
    (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection src x).Path s fs) (env : Full.CheckEnv) :
    check_modifier_check bytes x h info s ⦃ r => Found r
      (Full.ChoiceModifierCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.modifierCheckIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Modifiers.issue_eq _ _ _ (Full.Modifiers.modifiers_items n), check_modifier_check]
  simp only [generic_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .typeParameter
  · have silent : Full.Modifiers.steps n (Full.CheckCursor.path fs) = none := by
      cases Full.CheckCursor.path fs with
      | nil => rfl
      | cons a outer =>
        rw [Full.Modifiers.steps, beq_iff_eq.mpr on]
        rfl
    rw [silent, beq_iff_eq.mpr on]
    exact (WP.spec_ok _).mpr .none
  · rw [beq_eq_false_iff_ne.mpr on]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all node rfl)
    intro got found
    cases found with
    | none absent =>
      have silent : Full.Modifiers.steps n (Full.CheckCursor.path fs) = none := by
        cases Full.CheckCursor.path fs with
        | nil => rfl
        | cons a outer =>
          rw [Full.Modifiers.steps, Full.Modifiers.inspect,
            (Full.CheckView.absence _ _ absent).1, beq_eq_false_iff_ne.mpr on]
          rfl
      rw [silent]
      exact (WP.spec_ok _).mpr .none
    | some pos => exact inspect_spec all node path pos hdr on

theorem check_modifier_check_using {src : Slice U8} {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_modifier_check src x h info s ⦃ r => Found r
      (Full.ChoiceModifierCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_modifier_check_ready (complete_file valid) incoming hdr path f.env

end seedbed_typescript.check.modifier_check
