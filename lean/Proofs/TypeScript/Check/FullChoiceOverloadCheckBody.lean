import Proofs.TypeScript.Check.FullChoiceOverloadCheckMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Check.FullOverloadGroup
import Proofs.TypeScript.Check.FullSite
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.overload_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)
open property_key

private abbrev Found := Reports Full.ChoiceOverloadCheck.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

def label : Fault → Alternative .overload_check
  | .Visibility => ⟨"visibility", by decide⟩
  | .Optional => ⟨"optional", by decide⟩
  | .Abstract => ⟨"abstract", by decide⟩
  | .Static => ⟨"static", by decide⟩
  | .Name => ⟨"name", by decide⟩
  | .Constructor => ⟨"constructor", by decide⟩
  | .Missing => ⟨"missing", by decide⟩
  | .Consecutive => ⟨"consecutive", by decide⟩
  | .Constructors => ⟨"multiple_constructors", by decide⟩
  | .Functions => ⟨"multiple_functions", by decide⟩
  | .Export => ⟨"export", by decide⟩
  | .Ambient => ⟨"ambient", by decide⟩

private theorem report_fault (f : Fault) (at_ : text.Span) (want : Span) (eq : specSpan at_ = want) :
    report f at_ ⦃ i => Found (some i) (some (label f, want)) ⦄ := by
  cases f with
  | Visibility => exact marks.emit_visibility_spec _ _ eq
  | Optional => exact marks.emit_optional_spec _ _ eq
  | Abstract => exact marks.emit_abstract_spec _ _ eq
  | Static => exact marks.emit_static_spec _ _ eq
  | Name => exact marks.emit_name_spec _ _ eq
  | Constructor => exact marks.emit_constructor_spec _ _ eq
  | Missing => exact marks.emit_missing_spec _ _ eq
  | Consecutive => exact marks.emit_consecutive_spec _ _ eq
  | Constructors => exact marks.emit_multiple_constructors_spec _ _ eq
  | Functions => exact marks.emit_multiple_functions_spec _ _ eq
  | Export => exact marks.emit_export_spec _ _ eq
  | Ambient => exact marks.emit_ambient_spec _ _ eq

private def unnamed (env : Full.CheckEnv) (n : Full.Node) : Option Span :=
  (Full.OperandCheck.tokenAt env
    (((n.itemsAt "modifiers").map fun xs => xs.span.stop).getD n.span.start)).map fun t =>
      ⟨n.span.start, t.stop⟩

private theorem span_eq (env : Full.CheckEnv) (n : Full.Node) : Full.overloadSpan env n =
    match n.atRole "name" with
    | some title => some title.span
    | none => unnamed env n := by
  rw [Full.overloadSpan, unnamed, Full.OperandCheck.tokenAt]
  cases n.atRole "name" with
  | some title => rfl
  | none =>
    dsimp only
    cases Initial.scan env.src _ .normal env.kind.mode <;> rfl

private theorem anonymous_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) {info : Header} (hdr : HeaderRel info n) :
    anonymous src x h info ⦃ r => r.map specSpan = unnamed env n ⦄ := by
  have start : info.span.start.val = n.span.start := congrArg Span.start hdr.span
  have scan (pos : Usize) : (do
      let o1 ← operand.token_at src x pos
      match o1 with
      | none => ok none
      | some token => ok (some { token with start := info.span.start })) ⦃ r =>
        r.map specSpan = (Full.OperandCheck.tokenAt env pos.val).map fun t =>
          ⟨n.span.start, t.stop⟩ ⦄ := by
    apply WP.spec_bind (operand.token_at_spec src x pos env bytes kind)
    intro got eq
    rw [← eq, ← start]
    cases got <;> exact (WP.spec_ok _).mpr rfl
  rw [anonymous, unnamed]
  apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all node rfl)
  intro got found
  have choice : (match got with
      | none => ok (info, info.span.start)
      | some slot => do
        let o1 ← items x h slot
        match o1 with
        | none => ok (info, info.span.start)
        | some modifiers => ok (info, modifiers.span.stop)) ⦃ r => r.1 = info ∧
          r.2.val = ((n.itemsAt "modifiers").map fun xs => xs.span.stop).getD n.span.start ⦄ := by
    cases found with
    | none absent =>
      rw [(Full.CheckView.absence _ _ absent).2]
      exact (WP.spec_ok _).mpr ⟨rfl, start⟩
    | some position =>
      obtain ⟨v, slot⟩ := Full.CheckView.located_slot position
      apply WP.spec_bind (items_spec (all.fields node) slot)
      intro got group
      change check_view.Group got (n.itemsAt "modifiers") at group
      generalize n.itemsAt "modifiers" = value at group ⊢
      cases group with
      | none => exact (WP.spec_ok _).mpr ⟨rfl, start⟩
      | some span _ _ => exact (WP.spec_ok _).mpr ⟨rfl, congrArg Span.stop span⟩
  apply WP.spec_bind choice
  rintro ⟨info1, pos⟩ ⟨eq, at_⟩
  dsimp only at eq at_
  subst eq
  rw [← at_]
  exact scan pos

private def placed (env : Full.CheckEnv) (n : Full.Node) (f : Fault) :
    Option (Alternative .overload_check × Span) :=
  (Full.overloadSpan env n).map fun span => (label f, span)

private theorem mark_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (f : Fault) :
    mark src x h f ⦃ r => Found r (placed env n f) ⦄ := by
  have spot : located src x h ⦃ r => r.map specSpan = Full.overloadSpan env n ⦄ := by
    rw [located, span_eq]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | some title => exact (WP.spec_ok _).mpr (congrArg some title.span)
    | none =>
      apply WP.spec_bind (all.header node)
      rintro _ ⟨info, rfl, hdr⟩
      exact anonymous_spec all node env bytes kind hdr
  rw [mark, placed]
  apply WP.spec_bind spot
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr .none
  | some at_ => exact report_spec (report_fault f at_ _ rfl)

private theorem exported_eq {seen : modifiers.Seen} {m : Full.Node} (facts : seen.Facts m)
    (implicit : Bool) : exported seen m.flags.ambient implicit = ok (m.exportedIn implicit) := by
  rw [exported, Full.Node.exportedIn, facts.exported, facts.declared]
  cases m.hasModifier .exportKeyword <;> cases implicit <;> cases m.flags.ambient <;>
    cases m.hasModifier .declareKeyword <;> rfl

private theorem source_file_eq (t : Tag) : source_file t = ok (t.view == .sourceFile) := by
  cases t <;> rfl

private theorem module_block_eq (t : Tag) : module_block t = ok (t.view == .moduleBlock) := by
  cases t <;> rfl

private theorem exporting_eq (t : Tag) :
    exporting t = ok (t.view == .exportDeclaration || t.view == .exportAssignment) := by
  cases t <;> rfl

private theorem reexports_loop_spec (all : Complete (specSource src) x)
    {owner : Handle} {p : Full.Node} (above : At (specSource src) x owner p) {slot : Usize}
    {role : String} (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role)
    (i : Usize) (clear_ : ((p.childrenAt role).take i.val).any Full.Node.exporting = false) :
    reexports_loop i x owner slot ⦃ r => r = (p.childrenAt role).any Full.Node.exporting ⦄ := by
  rw [reexports_loop]
  apply WP.spec_bind (roles.child_room_spec all above position i)
  rintro r ⟨view, room⟩
  generalize found : (p.childrenAt role)[i.val]? = result at view
  cases view with
  | none =>
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp found)] at clear_
    exact (WP.spec_ok _).mpr clear_.symm
  | @some k m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room k rfl
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    dsimp only
    rw [exporting_eq, hdr.tag, Std.bind_ok]
    cases yes : m.kind == .exportDeclaration || m.kind == .exportAssignment with
    | true =>
      refine (WP.spec_ok _).mpr (Eq.symm (List.any_eq_true.mpr ⟨m, ?_, yes⟩))
      rw [← eq]
      exact List.getElem_mem inside
    | false =>
      have next_ : (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
        clear * - fits
        step as ⟨j, move⟩
        exact move
      apply WP.spec_bind next_
      intro j move
      refine reexports_loop_spec all above position j ?_
      rw [move, List.take_succ_eq_append_getElem inside, eq, List.any_append, clear_,
        List.any_cons, List.any_nil, Full.Node.exporting, yes]
      rfl
termination_by (p.childrenAt role).length - i.val
decreasing_by scalar_decr_tac

private theorem global_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) :
    global x s ⦃ r => r = (((Full.CheckCursor.path fs).drop 1).head?).any
      (·.parent.flags.globalAugmentation) ⦄ := by
  rw [global]
  apply WP.spec_bind (signatures.parent_spec path 1#usize)
  intro got found
  change ChildView _ _ got
    ((((Full.CheckCursor.path fs).drop 1).head?).map Full.Ancestor.parent) at found
  generalize ((Full.CheckCursor.path fs).drop 1).head? = value at found ⊢
  cases value with
  | none =>
    cases found
    exact (WP.spec_ok _).mpr rfl
  | some a =>
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      exact (WP.spec_ok _).mpr (congrArg Full.Flags.globalAugmentation hdr.flags)

private theorem opened_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) {frame : Frame} {p : Full.Node}
    {role : String} (above : At (specSource src) x frame.parent p) (code : RoleRel frame.role role)
    {slot : Usize} (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role) :
    opened x frame s slot ⦃ r => r = Full.exportContext ⟨p, role⟩
      ((Full.CheckCursor.path fs).drop 1).head? ⦄ := by
  have held : holds x frame s ⦃ r => r = (role == "statements" && (p.kind == .sourceFile ||
      (p.kind == .moduleBlock && !((((Full.CheckCursor.path fs).drop 1).head?).any
        (·.parent.flags.globalAugmentation))))) ⦄ := by
    rw [holds, site.role_eq code 0#usize "statements" rfl, Std.bind_ok]
    cases role == "statements" with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (all.header above)
      rintro _ ⟨info, rfl, hdr⟩
      dsimp only
      rw [source_file_eq, hdr.tag, Std.bind_ok]
      cases p.kind == .sourceFile with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [module_block_eq, hdr.tag, Std.bind_ok]
        cases p.kind == .moduleBlock with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (global_spec all path)
          rintro _ rfl
          refine (WP.spec_ok _).mpr ?_
          generalize List.head? _ = up
          cases up.any (·.parent.flags.globalAugmentation) <;> rfl
  rw [opened, Full.exportContext]
  apply WP.spec_bind held
  rintro _ rfl
  dsimp only
  cases role == "statements" && _ with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reexports_loop_spec all above position 0#usize rfl)
    rintro _ rfl
    refine (WP.spec_ok _).mpr ?_
    cases (p.childrenAt role).any Full.Node.exporting <;> rfl

private theorem disagreement_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) {c : Handle} {m : Full.Node} (there : At (specSource src) x c m)
    (implicit : Bool) :
    disagreement x a c implicit ⦃ r => r.map label = Full.agreementIssue implicit n m ⦄ := by
  rw [disagreement, Full.agreementIssue]
  apply WP.spec_bind (modifiers.facts_spec all there)
  intro seen facts
  apply WP.spec_bind (all.header there)
  rintro _ ⟨info, rfl, hdr⟩
  rw [own.seen.abstract, facts.abstract,
    show a.info.flags.ambient = n.flags.ambient from congrArg Full.Flags.ambient own.info.flags]
  apply WP.spec_bind (Pₘ := fun b => b = m.flags.ambient)
    ((WP.spec_ok _).mpr (congrArg Full.Flags.ambient hdr.flags))
  rintro _ rfl
  rw [exported_eq own.seen, exported_eq facts, Std.bind_ok, Std.bind_ok]
  cases n.exportedIn implicit != m.exportedIn implicit with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    cases n.flags.ambient != m.flags.ambient with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (class_member_check.level_spec own.seen)
      intro i hi
      apply WP.spec_bind (class_member_check.level_spec facts)
      intro j hj
      have level : (i != j) = (n.accessLevel != m.accessLevel) := by
        rw [← hi, ← hj]
        by_cases same : i = j
        · rw [same, bne_self_eq_false, bne_self_eq_false]
        · rw [bne_iff_ne.mpr same, bne_iff_ne.mpr fun eq => same (UScalar.eq_of_val_eq eq)]
      rw [level]
      cases n.accessLevel != m.accessLevel with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        cases n.hasModifier .abstractKeyword != m.hasModifier .abstractKeyword with
        | true => exact (WP.spec_ok _).mpr rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (signatures.has_spec (key := 5#usize) (role := "questionToken") all
            own.node rfl)
          rintro _ rfl
          apply WP.spec_bind (signatures.has_spec (key := 5#usize) (role := "questionToken") all
            there rfl)
          rintro _ rfl
          cases n.hasRole "questionToken" != m.hasRole "questionToken" <;>
            exact (WP.spec_ok _).mpr rfl

private def neighbour (bytes : Source) (n : Full.Node) : Option Full.Node → Neighbour
  | none => .Unrelated
  | some m =>
    if n.kind == m.kind then
      if Full.sameName bytes n m then
        if n.hasModifier .staticKeyword == m.hasModifier .staticKeyword then .Settled
        else .Fault .Static
      else if m.hasRole "body" then
        if (m.memberKey bytes).isSome then .Fault .Name else .Settled
      else .Unrelated
    else .Unrelated

private theorem adjacent_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) {c : Handle} {m : Full.Node} (there : At (specSource src) x c m) :
    adjacent src x a c ⦃ r => r = neighbour (specSource src) n (some m) ⦄ := by
  rw [adjacent, neighbour]
  apply WP.spec_bind (all.header there)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [sort_eq, same_sort_eq, own.sort, hdr.tag, Std.bind_ok]
  cases n.kind == m.kind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (alike_spec all own there hdr.tag)
    rintro _ rfl
    cases Full.sameName (specSource src) n m with
    | true =>
      apply WP.spec_bind (modifiers.facts_spec all there)
      intro seen facts
      rw [facts.fixed, own.seen.fixed]
      cases n.hasModifier .staticKeyword <;> cases m.hasModifier .staticKeyword <;>
        exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (signatures.has_spec (key := 21#usize) (role := "body") all there rfl)
      rintro _ rfl
      cases m.hasRole "body" with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        apply WP.spec_bind (member_key_spec all there)
        intro got owned
        generalize m.memberKey (specSource src) = value at owned ⊢
        cases owned <;> exact (WP.spec_ok _).mpr rfl

private def unfinishedFault (n : Full.Node) : Fault :=
  if n.kind == .«constructor» then .Constructor
  else if n.hasModifier .abstractKeyword then .Consecutive
  else .Missing

private def wants (n : Full.Node) (later : Bool) : Bool :=
  !n.flags.ambient && !(n.hasRole "body") &&
    (later || (!n.hasModifier .abstractKeyword && !(n.hasRole "questionToken")))

private def implemented (env : Full.CheckEnv) (n : Full.Node) (next : Option Full.Node)
    (later : Bool) : Option (Alternative .overload_check × Span) :=
  if wants n later then
    match neighbour env.src n next with
    | .Settled => none
    | .Fault f => next.bind fun m => placed env m f
    | .Unrelated => placed env n (unfinishedFault n)
  else none

private theorem unfinished_placed (env : Full.CheckEnv) (n : Full.Node) : (do
    let span ← Full.overloadSpan env n
    if n.kind == .«constructor» then
      return ((⟨"constructor", by decide⟩ : Alternative .overload_check), span)
    if n.hasModifier .abstractKeyword then return (⟨"consecutive", by decide⟩, span)
    return (⟨"missing", by decide⟩, span)) = placed env n (unfinishedFault n) := by
  rw [placed, unfinishedFault]
  cases Full.overloadSpan env n with
  | none => rfl
  | some span =>
    cases n.kind == .«constructor» <;> cases n.hasModifier .abstractKeyword <;> rfl

private theorem implemented_eq (env : Full.CheckEnv) (n : Full.Node) (xs : List Full.Node)
    (later : Bool) :
    Full.expectedImplementation env n xs later = implemented env n xs.head? later := by
  rw [Full.expectedImplementation, implemented, wants]
  dsimp only
  cases !n.flags.ambient && !(n.hasRole "body") &&
    (later || (!n.hasModifier .abstractKeyword && !(n.hasRole "questionToken"))) with
  | false => rfl
  | true =>
    cases xs with
    | nil => exact unfinished_placed env n
    | cons m rest =>
      rw [List.head?_cons, neighbour]
      dsimp only
      have flip : (m.kind == n.kind) = (n.kind == m.kind) := Bool.beq_comm
      rw [flip]
      cases n.kind == m.kind with
      | false => exact unfinished_placed env n
      | true =>
        cases Full.sameName env.src n m with
        | true =>
          rw [bne]
          cases n.hasModifier .staticKeyword == m.hasModifier .staticKeyword with
          | true => rfl
          | false =>
            change _ = placed env m .Static
            rw [placed]
            cases Full.overloadSpan env m <;> rfl
        | false =>
          cases m.hasRole "body" with
          | false => exact unfinished_placed env n
          | true =>
            cases (m.memberKey env.src).isSome with
            | false => rfl
            | true =>
              change _ = placed env m .Name
              rw [placed]
              cases Full.overloadSpan env m <;> rfl

private theorem expected_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) (later : Bool) :
    expected x a later ⦃ r => r = wants n later ⦄ := by
  rw [expected, wants, own.seen.abstract,
    show a.info.flags.ambient = n.flags.ambient from congrArg Full.Flags.ambient own.info.flags]
  cases n.flags.ambient with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (signatures.has_spec (key := 21#usize) (role := "body") all own.node rfl)
    rintro _ rfl
    cases n.hasRole "body" with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      cases later with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        cases n.hasModifier .abstractKeyword with
        | true => exact (WP.spec_ok _).mpr rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (signatures.has_spec (key := 5#usize) (role := "questionToken") all
            own.node rfl)
          rintro _ rfl
          cases n.hasRole "questionToken" <;> exact (WP.spec_ok _).mpr rfl

private theorem unfinished_spec {a : Subject} (own : a.Rel src x n) :
    unfinished a.sort a.seen.is_abstract ⦃ r => r = unfinishedFault n ⦄ := by
  rw [unfinished, unfinishedFault, constructor_eq, own.sort, own.seen.abstract, Std.bind_ok]
  cases n.kind == .«constructor» <;> cases n.hasModifier .abstractKeyword <;>
    exact (WP.spec_ok _).mpr rfl

private theorem implementation_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) {g : Group} {xs : List Full.Node}
    (rel : g.Rel src x n xs) :
    implementation src x a g ⦃ r => Found r (implemented env n (after n xs).head?
      ((after n xs).any (paired (specSource src) n))) ⦄ := by
  have finish : (do
      let f ← unfinished a.sort a.seen.is_abstract
      mark src x a.node f) ⦃ r => Found r (placed env n (unfinishedFault n)) ⦄ := by
    apply WP.spec_bind (unfinished_spec own)
    rintro _ rfl
    exact mark_spec all own.node env bytes kind _
  rw [implementation, implemented, rel.later, bytes]
  apply WP.spec_bind (expected_spec all own _)
  rintro _ rfl
  cases wants n _ with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    simp only [↓reduceIte]
    have next := rel.next
    generalize g.next = got at next ⊢
    generalize (after n xs).head? = answer at next ⊢
    cases next with
    | none => exact finish
    | @some c m there =>
      apply WP.spec_bind (adjacent_spec all own there)
      rintro _ rfl
      cases neighbour (specSource src) n (some m) with
      | Settled => exact (WP.spec_ok _).mpr .none
      | Fault f => exact mark_spec all there env bytes kind f
      | Unrelated => exact finish

private def repeatedFault (n : Full.Node) : Fault :=
  if n.kind == .«constructor» then .Constructors else .Functions

private def settle (env : Full.CheckEnv) (n : Full.Node) (xs : List Full.Node)
    (implicit : Bool) :
    Option (Alternative .overload_check × Span) :=
  if decide (1 < (bodies env.src n xs).length) then placed env n (repeatedFault n)
  else ((bodies env.src n xs).head?.or (matching env.src n xs).head?).bind fun c =>
    match Full.agreementIssue implicit n c with
    | some issue => (Full.overloadSpan env n).map fun span => (issue, span)
    | none =>
      if n.kind == .methodSignature then none
      else implemented env n (after n xs).head? ((after n xs).any (paired env.src n))

private theorem compared_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) {g : Group} {xs : List Full.Node}
    (rel : g.Rel src x n xs) (implicit : Bool) :
    compared src x a g implicit ⦃ r => Found r (settle env n xs implicit) ⦄ := by
  rw [compared, settle, rel.several, bytes]
  cases decide (1 < (bodies (specSource src) n xs).length) with
  | true =>
    simp only [↓reduceIte]
    have repeat_ : repeated a.sort ⦃ r => r = repeatedFault n ⦄ := by
      rw [repeated, repeatedFault, constructor_eq, own.sort, Std.bind_ok]
      cases n.kind == .«constructor» <;> exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind repeat_
    rintro _ rfl
    exact mark_spec all own.node env bytes kind _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have pick : canonical g ⦃ r => ChildView (specSource src) x r
        ((bodies (specSource src) n xs).head?.or (matching (specSource src) n xs).head?) ⦄ := by
      rw [canonical]
      have body := rel.body
      have first := rel.first
      generalize g.body = b at body ⊢
      generalize (bodies (specSource src) n xs).head? = wanted at body ⊢
      cases body with
      | none => exact (WP.spec_ok _).mpr first
      | some present => exact (WP.spec_ok _).mpr (.some present)
    apply WP.spec_bind pick
    intro got chosen
    generalize (bodies (specSource src) n xs).head?.or _ = wanted at chosen ⊢
    cases chosen with
    | none => exact (WP.spec_ok _).mpr .none
    | @some c m there =>
      rw [Option.bind_some]
      apply WP.spec_bind (disagreement_spec all own there implicit)
      intro got eq
      rw [← eq]
      cases got with
      | some f => exact mark_spec all own.node env bytes kind f
      | none =>
        dsimp only [Option.map_none]
        rw [signature_eq, own.sort, Std.bind_ok]
        cases n.kind == .methodSignature with
        | true => exact (WP.spec_ok _).mpr .none
        | false => exact implementation_spec all own env bytes kind rel

private theorem chosen_kind (k : Full.Kind) :
    [Full.Kind.functionDeclaration, .methodDeclaration, .methodSignature,
      .«constructor»].contains k = (choose k).isSome := by
  cases k <;> rfl

private def body (env : Full.CheckEnv) (n : Full.Node) (P : List Full.Ancestor) :
    Option (Alternative .overload_check × Span) :=
  if (choose n.kind).isSome then P.head?.bind fun a =>
    if a.role == "statements" || a.role == "members" then
      settle env n (a.parent.childrenAt a.role)
        (n.flags.ambient && Full.exportContext a (P.drop 1).head?)
    else none
  else none

private theorem settle_eq (env : Full.CheckEnv) (n : Full.Node) (xs : List Full.Node)
    (implicit : Bool) : (do
    let first ← (matching env.src n xs).head?
    if (bodies env.src n xs).length > 1 then
      let span ← Full.overloadSpan env n
      if n.kind == .«constructor» then
        return ((⟨"multiple_constructors", by decide⟩ : Alternative .overload_check), span)
      return (⟨"multiple_functions", by decide⟩, span)
    if let some issue := Full.agreementIssue implicit n ((bodies env.src n xs).head?.getD first) then
      return (issue, ← Full.overloadSpan env n)
    guard (n.kind != .methodSignature)
    Full.expectedImplementation env n (after n xs) ((after n xs).any (paired env.src n))) =
      settle env n xs implicit := by
  rw [settle, implemented_eq]
  have none_ (eq : (matching env.src n xs).head? = none) : bodies env.src n xs = [] := by
    rw [bodies, List.head?_eq_none_iff.mp eq]
    rfl
  cases head : (matching env.src n xs).head? with
  | none =>
    rw [none_ head]
    rfl
  | some first =>
    generalize implemented env n _ _ = rest
    generalize bodies env.src n xs = ys
    by_cases many : 1 < ys.length
    · rw [ite_eq_left (decide_eq_true many)]
      change (if ys.length > 1 then _ else _) = _
      rw [ite_eq_left many, placed, repeatedFault]
      cases Full.overloadSpan env n with
      | none => rfl
      | some span => cases n.kind == .«constructor» <;> rfl
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact many)]
      change (if ys.length > 1 then _ else _) = _
      rw [ite_eq_right many]
      have same : ys.head?.or (some first) = some (ys.head?.getD first) := by
        cases ys <;> rfl
      rw [same, Option.bind_some]
      cases Full.agreementIssue implicit n (ys.head?.getD first) with
      | some issue => cases Full.overloadSpan env n <;> rfl
      | none =>
        rw [bne]
        cases n.kind == .methodSignature <;> rfl

private theorem issue_eq (env : Full.CheckEnv) (n : Full.Node) (P : List Full.Ancestor) :
    Full.overloadIssue env ⟨n, P⟩ = body env n P := by
  rw [Full.overloadIssue, body]
  dsimp only
  rw [chosen_kind]
  cases (choose n.kind).isSome with
  | false => rfl
  | true =>
    cases P.head? with
    | none => rfl
    | some a =>
      simp only [guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      cases a.role == "statements" || a.role == "members" with
      | false => rfl
      | true => exact settle_eq env n _ _

private theorem listed_spec {f : Frame} {role : String} (code : RoleRel f.role role) :
    listed f ⦃ r => match r with
      | none => (role == "statements" || role == "members") = false
      | some key => Full.CheckView.roleKey key.val = some role ∧
          (role == "statements" || role == "members") = true ⦄ := by
  rw [listed, site.role_eq code 0#usize "statements" rfl, Std.bind_ok]
  cases first : role == "statements" with
  | true =>
    refine (WP.spec_ok _).mpr ⟨?_, rfl⟩
    rw [beq_iff_eq.mp first]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [site.role_eq code 8#usize "members" rfl, Std.bind_ok]
    cases second : role == "members" with
    | true =>
      refine (WP.spec_ok _).mpr ⟨?_, rfl⟩
      rw [beq_iff_eq.mp second]
      rfl
    | false => exact (WP.spec_ok _).mpr rfl

theorem check_overload_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_overload_check src x h s ⦃ r => Found r
      (Full.ChoiceOverloadCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.overloadIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  have made : subject src x h ⦃ r => match r with
      | none => (choose n.kind).isSome = false
      | some a => a.Rel src x n ∧ (choose n.kind).isSome = true ⦄ := by
    rw [subject]
    apply WP.spec_bind (all.header incoming)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [sort_eq, hdr.tag, Std.bind_ok]
    have known := kind_chosen n.kind
    generalize choose n.kind = chosen at known ⊢
    cases chosen with
    | none => exact (WP.spec_ok _).mpr rfl
    | some so =>
      apply WP.spec_bind (member_key_spec all incoming)
      intro key owned
      apply WP.spec_bind (modifiers.facts_spec all incoming)
      intro seen facts
      exact (WP.spec_ok _).mpr ⟨⟨incoming, hdr, beq_iff_eq.mp known, owned, facts⟩, rfl⟩
  rw [check_overload_check, issue_eq, body]
  apply WP.spec_bind made
  intro got valid
  cases got with
  | none =>
    rw [valid]
    exact (WP.spec_ok _).mpr .none
  | some a =>
    obtain ⟨own, yes⟩ := valid
    rw [yes, ite_eq_left rfl]
    apply WP.spec_bind (path.ancestor 0#usize)
    intro got up
    change (projection (specSource src) x).Parent got (Full.CheckCursor.path fs)[0]? at up
    rw [← List.head?_eq_getElem?] at up
    generalize (Full.CheckCursor.path fs).head? = top at up ⊢
    cases up with
    | none => exact (WP.spec_ok _).mpr .none
    | @some frame p role above code =>
      rw [Option.bind_some]
      apply WP.spec_bind (listed_spec code)
      intro got named
      cases got with
      | none =>
        dsimp only at named ⊢
        rw [named]
        exact (WP.spec_ok _).mpr .none
      | some key =>
        obtain ⟨known, on⟩ := named
        dsimp only
        rw [on, ite_eq_left rfl]
        have open_ {slot : Usize}
            (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role) :
            (if a.info.flags.ambient = true then opened x frame s slot else ok false) ⦃
            r => r = (n.flags.ambient && Full.exportContext ⟨p, role⟩
              ((Full.CheckCursor.path fs).drop 1).head?) ⦄ := by
          rw [show a.info.flags.ambient = n.flags.ambient from
            congrArg Full.Flags.ambient own.info.flags]
          cases n.flags.ambient with
          | false => exact (WP.spec_ok _).mpr rfl
          | true => exact opened_spec all path above code position
        apply WP.spec_bind (roles.locate_spec all above known)
        intro got found
        cases found with
        | none absent =>
          rw [(Full.CheckView.absence _ _ absent).1]
          exact (WP.spec_ok _).mpr .none
        | some position =>
          apply WP.spec_bind (gather_spec all own above position)
          intro g rel
          apply WP.spec_bind (open_ position)
          rintro _ rfl
          exact compared_spec all own env bytes kind rel _

theorem check_overload_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs) :
    check_overload_check src x h s ⦃ r => Found r
      (Full.ChoiceOverloadCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_overload_check_ready (complete_file valid) incoming path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.overload_check
