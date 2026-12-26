import Proofs.TypeScript.Check.FullChoiceAmbientCheckMarks
import Proofs.TypeScript.Check.FullDeclareReads
import Proofs.TypeScript.Check.FullNameChain
import Proofs.TypeScript.Check.FullReference
import Proofs.TypeScript.Check.FullJumpKey
import Proofs.TypeScript.Check.FullVariableList
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Parser.FullFileElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.ambient_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceAmbientCheck.group

private theorem source_file_eq (t : Tag) : source_file t = ok (t.view == .sourceFile) := by
  cases t <;> rfl

private theorem declaration_eq (t : Tag) :
    declaration t = ok (Full.Declares.declaration t.view) := by
  cases t <;> rfl

private theorem module_block_eq (t : Tag) : module_block t = ok (t.view == .moduleBlock) := by
  cases t <;> rfl

private theorem block_eq (t : Tag) : block t = ok (t.view == .block) := by
  cases t <;> rfl

private theorem executable_eq (t : Tag) :
    executable t = ok (Full.executableStatement t.view) := by
  cases t <;> rfl

private theorem container_eq (t : Tag) :
    container t = ok (Full.Declares.container t.view) := by
  cases t <;> rfl

private theorem number_eq (t : Tag) : number t = ok t.view.numeric := by
  cases t <;> rfl

private theorem numeric_eq (t : Tag) : numeric t = ok (t.view == .numericLiteral) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t =
    ok (t.view == .stringLiteral || t.view == .noSubstitutionTemplateLiteral) := by
  cases t <;> rfl

private theorem truth_eq (t : Tag) :
    truth t = ok (t.view == .trueKeyword || t.view == .falseKeyword) := by
  cases t <;> rfl

private theorem prefix_eq (t : Tag) : «prefix» t = ok (t.view == .prefixUnaryExpression) := by
  cases t <;> rfl

private theorem property_access_eq (t : Tag) :
    property_access t = ok (t.view == .propertyAccessExpression) := by
  cases t <;> rfl

private theorem element_access_eq (t : Tag) :
    element_access t = ok (t.view == .elementAccessExpression) := by
  cases t <;> rfl

private theorem variable_eq (t : Tag) : «variable» t = ok (t.view == .variableDeclaration) := by
  cases t <;> rfl

private theorem property_eq (t : Tag) : property t = ok (t.view == .propertyDeclaration) := by
  cases t <;> rfl

private theorem assignment_eq (t : Tag) : assignment t = ok (t.view == .exportAssignment) := by
  cases t <;> rfl

private theorem minus_eq (k : Option token.TokenKind) :
    minus k = ok (k.map specTokenKind == some .minus) := by
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem label_eq {r : Role} {key : String} (hr : RoleRel r key) (i : Usize)
    (label : String) (known : Full.CheckView.roleKey i.val = some label) :
    decide (r = i) = (key == label) := by
  have eq := site.role_eq hr i label known
  rw [site.role] at eq
  exact (WP.spec_ok (p := (· = (key == label))) _).mp (eq ▸ (WP.spec_ok _).mpr rfl)

private theorem bare_spec (s : modifiers.Seen) (xs : List Full.Node)
    (eq : s.view = Full.Modifiers.collect xs.reverse) :
    bare s ⦃ r => r = Full.Declares.bare (Full.Modifiers.collect xs) ⦄ := by
  have a : s.declare = Full.Modifiers.has xs .declareKeyword :=
    (congrArg Full.Modifiers.Seen.declared eq).trans (modifiers.has_reverse _ _)
  have b : s.export = Full.Modifiers.has xs .exportKeyword :=
    (congrArg Full.Modifiers.Seen.exported eq).trans (modifiers.has_reverse _ _)
  have c : s.default = Full.Modifiers.has xs .defaultKeyword :=
    (congrArg Full.Modifiers.Seen.defaulted eq).trans (modifiers.has_reverse _ _)
  rw [bare, a, b, c]
  change _ ⦃ r => r = !(Full.Modifiers.has xs .declareKeyword ||
    (Full.Modifiers.has xs .exportKeyword || Full.Modifiers.has xs .defaultKeyword)) ⦄
  cases Full.Modifiers.has xs .declareKeyword <;> cases Full.Modifiers.has xs .exportKeyword <;>
    cases Full.Modifiers.has xs .defaultKeyword <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;>
    exact (WP.spec_ok _).mpr (by decide)

variable {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem needs_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) :
    needs x h info.tag ⦃ r => r = Full.needsDeclare n ⦄ := by
  rw [needs, Full.Declares.needs_eq]
  simp only [declaration_eq, hdr.tag, Std.bind_ok]
  cases Full.Declares.declaration n.kind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (modifiers.collect_spec all node)
    intro seen eq
    exact bare_spec seen _ eq

private def loose (x : SourceFile) (h : Handle) : Finder text.Span where
  run i := undeclared_loop i x h
  test k info := needs x k info.tag
  out info := info.span

private theorem loose_unroll (x : SourceFile) (h : Handle) : (loose x h).Unroll x h 0#usize := by
  intro i
  simp only [loose]
  rw [undeclared_loop]
  rfl

private def early (x : SourceFile) (h : Handle) : Finder text.Span where
  run i := first_executable_loop i x h
  test _ info := executable info.tag
  out info := info.span

private theorem early_unroll (x : SourceFile) (h : Handle) : (early x h).Unroll x h 0#usize := by
  intro i
  simp only [early]
  rw [first_executable_loop]
  rfl

private theorem container_slot {k : Full.Kind} (on : Full.Declares.container k = true) :
    (k.layout.map Full.Slot.name)[(0#usize).val]? = some "statements" := by
  cases k <;> first | rfl | cases on

private theorem same_spec (a b : text.Span) :
    same a b ⦃ r => r = (specSpan a == specSpan b) ⦄ := by
  rw [same]
  by_cases p : a.start = b.start
  · by_cases q : a.stop = b.stop
    · have eq : specSpan a = specSpan b := by rw [specSpan, specSpan, p, q]
      simp only [p, q, ↓reduceIte, decide_true]
      exact (WP.spec_ok _).mpr (beq_iff_eq.mpr eq).symm
    · have ne : specSpan a ≠ specSpan b := fun eq => q (by
        have at_ : a.stop.val = b.stop.val := congrArg Span.stop eq
        scalar_tac)
      simp only [p, q, ↓reduceIte, decide_false]
      exact (WP.spec_ok _).mpr (beq_eq_false_iff_ne.mpr ne).symm
  · have ne : specSpan a ≠ specSpan b := fun eq => p (by
      have at_ : a.start.val = b.start.val := congrArg Span.start eq
      scalar_tac)
    simp only [p, ↓reduceIte]
    exact (WP.spec_ok _).mpr (beq_eq_false_iff_ne.mpr ne).symm

private theorem redundant_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {outer : Header} {parent : Full.Node} (seen : HeaderRel outer parent) :
    redundant x h outer ⦃ r => r.map specSpan = Full.Declares.redundant n parent ⦄ := by
  rw [redundant, Full.Declares.redundant]
  simp only [module_block_eq, seen.tag, Std.bind_ok, signatures.ambient_eq seen]
  cases parent.kind == .moduleBlock with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases parent.flags.ambient with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all node rfl)
      intro got found
      cases found with
      | none absent =>
        rw [(Full.CheckView.absence _ _ absent).1]
        exact (WP.spec_ok _).mpr rfl
      | some pos => exact declared_spec all node pos

private theorem magnitude_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) :
    magnitude x h info.tag ⦃ r => r.map Tag.view = n.magnitude ⦄ := by
  rw [magnitude, Full.Node.magnitude, site.token]
  simp only [prefix_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .prefixUnaryExpression with
  | false => exact (WP.spec_ok _).mpr (congrArg some hdr.tag)
  | true =>
    simp only [↓reduceIte]
    have word : site.token x h ⦃ r => r.map specTokenKind = n.slotToken 0 ⦄ := by
      rw [site.token]
      apply WP.spec_bind (word_of all node 0#usize)
      intro got eq
      cases got with
      | none => exact (WP.spec_ok _).mpr eq
      | some entry =>
        obtain ⟨role, value⟩ := entry
        cases value <;> exact (WP.spec_ok _).mpr eq
    rw [site.token] at word
    apply WP.spec_bind word
    intro got eq
    simp only [minus_eq, eq, Std.bind_ok]
    cases n.slotToken 0 == some .minus with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (roles.read_spec (key := 107#usize) (role := "operand") all node rfl)
      intro got found
      generalize n.atRole "operand" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some good => exact (WP.spec_ok _).mpr (congrArg some good.tag)

private theorem literal_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) :
    literal x h info.tag ⦃ r => r = Full.ambientLiteral n ⦄ := by
  rw [literal, Full.Declares.literal_eq]
  apply WP.spec_bind (magnitude_spec all node hdr)
  intro got eq
  rw [← eq]
  have last : (do
      let b ← truth info.tag
      if b then ok true else text info.tag) ⦃ r => r =
        ((n.kind == .trueKeyword || n.kind == .falseKeyword) ||
          (n.kind == .stringLiteral || n.kind == .noSubstitutionTemplateLiteral)) ⦄ := by
    simp only [truth_eq, text_eq, hdr.tag, Std.bind_ok]
    cases n.kind == .trueKeyword || n.kind == .falseKeyword <;> exact (WP.spec_ok _).mpr rfl
  cases got with
  | none => exact last
  | some base =>
    simp only [number_eq, Std.bind_ok, Option.map_some, Option.any_some]
    cases base.view.numeric with
    | true => exact (WP.spec_ok _).mpr rfl
    | false => exact last

private theorem index_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    index x h ⦃ r => r = (n.atRole "argumentExpression").any Full.enumIndex ⦄ := by
  rw [index]
  apply WP.spec_bind (roles.first_spec (key := 16#usize) (role := "argumentExpression")
    all node rfl)
  intro got found
  generalize n.atRole "argumentExpression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key v present =>
    rw [Option.any_some, Full.enum_index_eq]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [text_eq, hdr.tag, Std.bind_ok]
    cases v.kind == .stringLiteral || v.kind == .noSubstitutionTemplateLiteral with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (magnitude_spec all present hdr)
      intro got eq
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr rfl
      | some base =>
        simp only [numeric_eq]
        exact (WP.spec_ok _).mpr rfl

private theorem member_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) :
    member x h info.tag ⦃ r => r = Full.possibleEnum n ⦄ := by
  rw [member, Full.possibleEnum]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key v present =>
    rw [Option.any_some]
    apply WP.spec_bind (name_chain.valid_spec all present .Entity)
    intro got eq
    change _ = v.entityNameExpression at eq
    rw [← eq]
    cases got with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [property_access_eq, element_access_eq, hdr.tag, Std.bind_ok, ↓reduceIte]
      cases n.kind == .propertyAccessExpression with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        cases n.kind == .elementAccessExpression with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          rw [Bool.false_or, Bool.true_and]
          exact index_spec all node

private theorem constant_eq {info : Header} (hdr : HeaderRel info n) :
    constant info = ok (n.flags.declarationKind == some .const) := by
  rw [constant, ← variable_list.kind_eq hdr]
  cases info.flags.declaration with
  | none => rfl
  | some kind => cases kind <;> rfl

variable {src : Slice U8}

private theorem root_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (on : n.kind = .sourceFile) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    root src x h ⦃ r => Found r (Full.Declares.root env n) ⦄ := by
  rw [root, Full.Declares.root, SourceFile.kind]
  simp only [parser.full.file.ambient_eq, kind, Std.bind_ok]
  cases env.kind.ambient with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (Finder.spec (loose x h) all node (role := "statements")
      (by rw [on]; rfl) (loose_unroll x h) Full.needsDeclare
      (fun present good => needs_spec all present good) 0#usize)
    rintro _ ⟨hit, rfl, seen⟩
    change roles.Viewed hit ((n.childrenAt "statements").find? _) at seen
    generalize (n.childrenAt "statements").find? _ = answer at seen ⊢
    cases seen with
    | none => exact (WP.spec_ok _).mpr .none
    | @some bad v good =>
      have head : bad.span.start.val = v.span.start := congrArg Span.start good.span
      rw [Option.bind_some, ← head]
      apply WP.spec_bind (operand.token_at_spec src x bad.span.start env bytes kind)
      intro word eq
      rw [← eq]
      cases word with
      | none => exact (WP.spec_ok _).mpr .none
      | some => exact report_spec (marks.emit_declare_spec _ _ rfl)

private theorem statement_spec (all : Complete (specSource src) x) {k : Handle}
    {parent : Full.Node} (present : At (specSource src) x k parent)
    (on : Full.Declares.container parent.kind = true) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    statement src x k info.span ⦃ r => Found r (Full.Declares.statement env n parent) ⦄ := by
  rw [statement, Full.Declares.statement]
  apply WP.spec_bind (Finder.spec (early x k) all present (role := "statements")
    (container_slot on) (early_unroll x k) (fun s => Full.executableStatement s.kind) (by
      intro k v info _ good
      simp only [early, executable_eq, good.tag]
      exact (WP.spec_ok _).mpr rfl) 0#usize)
  rintro _ ⟨hit, rfl, seen⟩
  change roles.Viewed hit ((parent.childrenAt "statements").find? _) at seen
  generalize (parent.childrenAt "statements").find? _ = answer at seen ⊢
  cases seen with
  | none => exact (WP.spec_ok _).mpr .none
  | @some first v good =>
    rw [Option.bind_some, ← good.span, ← hdr.span]
    apply WP.spec_bind (same_spec first.span info.span)
    rintro _ rfl
    cases specSpan first.span == specSpan info.span with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
      intro word eq
      change _ = Full.OperandCheck.tokenAt env (specSpan info.span).start at eq
      rw [← eq]
      cases word with
      | none => exact (WP.spec_ok _).mpr .none
      | some => exact report_spec (marks.emit_statement_spec _ _ rfl)

private theorem exported_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    exported src x h ⦃ r => Found r (Full.Declares.exported env n) ⦄ := by
  rw [exported, Full.Declares.exported]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key v present =>
    rw [Option.bind_some]
    apply WP.spec_bind (name_chain.valid_spec all present .Entity)
    intro got eq
    change _ = v.entityNameExpression at eq
    rw [← eq]
    cases got with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (operand.span_spec src all present env bytes kind)
      intro got eq
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr .none
      | some => exact report_spec (marks.emit_assignment_spec _ _ rfl)

private theorem pick (a b : Bool) :
    (if a then ok (decide ¬ (b = true)) else ok false : Result Bool) = ok (a && !b) := by
  cases a <;> cases b <;> rfl

private theorem reported_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {k : Handle} {init : Full.Node}
    (present : At (specSource src) x k init) (fixed : Bool) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    reported src x h k fixed ⦃ r => Found r (Full.Declares.reported env n init fixed) ⦄ := by
  rw [reported, Full.Declares.reported]
  apply WP.spec_bind (all.header present)
  rintro _ ⟨value, rfl, good⟩
  obtain ⟨_, typed, rfl⟩ := parser.file.result_of_spec
    (signatures.has_spec (key := 6#usize) (role := "type") all node rfl)
  simp only [typed, Std.bind_ok]
  rw [pick, Std.bind_ok]
  have final := operand.span_spec src all present env bytes kind
  cases fixed && !n.hasRole "type" with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind final
    intro got eq
    rw [← eq]
    cases got with
    | none => exact (WP.spec_ok _).mpr .none
    | some => exact report_spec (marks.emit_initializer_spec _ _ rfl)
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (literal_spec all present good)
    rintro _ rfl
    cases Full.ambientLiteral init with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      apply WP.spec_bind (member_spec all present good)
      rintro _ rfl
      cases Full.possibleEnum init with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind final
        intro got eq
        rw [← eq]
        cases got with
        | none => exact (WP.spec_ok _).mpr .none
        | some => exact report_spec (marks.emit_constant_spec _ _ rfl)

private def settle (src : Slice U8) (x : SourceFile) (h init : Handle) (outer : Header) :
    Result (Option Issue) := do
  let s ← modifiers.collect x h
  let fixed ← if s.readonly then ok true else constant outer
  reported src x h init fixed

private def surround (src : Slice U8) (x : SourceFile) (h init : Handle) (path : Stack)
    (b : Bool) : Result (Option Issue) := do
  let o1 ← signatures.parent path 0#usize
  match o1 with
  | none => ok none
  | some owner =>
    let o2 ← header x owner
    match o2 with
    | none => ok none
    | some outer =>
      let o3 ← signatures.parent path 1#usize
      match o3 with
      | none => ok none
      | some above =>
        let o4 ← header x above
        match o4 with
        | none => ok none
        | some holder =>
          if b then
            let b1 ← reference.iteration holder.tag
            if b1 then ok none else settle src x h init outer
          else settle src x h init outer

private theorem settle_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {k : Handle} {init : Full.Node}
    (present : At (specSource src) x k init) {outer : Header} {owner : Full.Node}
    (seen : HeaderRel outer owner) (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    settle src x h k outer ⦃ r => Found r (Full.Declares.reported env n init
      (n.hasModifier .readonlyKeyword || owner.flags.declarationKind == some .const)) ⦄ := by
  rw [settle]
  apply WP.spec_bind (modifiers.collect_spec all node)
  intro mods eq
  have same : mods.readonly = n.hasModifier .readonlyKeyword :=
    (congrArg Full.Modifiers.Seen.readonly eq).trans (modifiers.has_reverse _ _)
  rw [same, constant_eq seen]
  cases n.hasModifier .readonlyKeyword <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;>
    exact reported_spec all node present _ env bytes kind

private theorem surround_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    {k : Handle} {init : Full.Node} (present : At (specSource src) x k init)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (b : Bool) :
    surround src x h k s b ⦃ r => Found r
      (((Full.CheckCursor.path fs).head?.map Full.Ancestor.parent).bind fun owner =>
        (((Full.CheckCursor.path fs).drop 1).head?.map Full.Ancestor.parent).bind fun holder =>
          if b && holder.kind.iterationBinding then none
          else Full.Declares.reported env n init (n.hasModifier .readonlyKeyword ||
            owner.flags.declarationKind == some .const)) ⦄ := by
  have first := signatures.parent_spec path 0#usize
  have second := signatures.parent_spec path 1#usize
  change _ ⦃ r => ChildView _ x r ((Full.CheckCursor.path fs).head?.map _) ⦄ at first
  change _ ⦃ r => ChildView _ x r (((Full.CheckCursor.path fs).drop 1).head?.map _) ⦄ at second
  rw [surround]
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = near at first ⊢
  generalize ((Full.CheckCursor.path fs).drop 1).head?.map Full.Ancestor.parent = far at second ⊢
  apply WP.spec_bind first
  intro got found
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | some close =>
    apply WP.spec_bind (all.header close)
    rintro _ ⟨outer, rfl, seen⟩
    apply WP.spec_bind second
    intro got found
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some _ holder top =>
      apply WP.spec_bind (all.header top)
      rintro _ ⟨above, rfl, good⟩
      have last := settle_spec all node present seen env bytes kind
      cases b with
      | false => exact last
      | true =>
        simp only [reference.iteration_eq, good.tag, Std.bind_ok, Option.bind_some, ↓reduceIte,
          Bool.true_and]
        cases holder.kind.iterationBinding with
        | true => exact (WP.spec_ok _).mpr .none
        | false => exact last

private theorem initial_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    initial src x h info.tag s ⦃ r => Found r
      (Full.Declares.initial env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [initial, Full.Declares.initial]
  simp only [variable_eq, property_eq, hdr.tag, Std.bind_ok]
  have read := roles.first_spec (key := 7#usize) (role := "initializer") all node rfl
  generalize n.atRole "initializer" = value at read ⊢
  have last (b : Bool) := fun {k : Handle} {init : Full.Node}
    (present : At (specSource src) x k init) =>
      surround_spec all node path present env bytes kind b
  cases n.kind == .variableDeclaration with
  | true =>
    simp only [↓reduceIte, Bool.true_or]
    apply WP.spec_bind read
    intro got found
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | some present => exact last true present
  | false =>
    cases n.kind == .propertyDeclaration with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      apply WP.spec_bind read
      intro got found
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | some present => exact last false present

private theorem body_spec {info outer : Header} (hdr : HeaderRel info n) {parent : Full.Node}
    (seen : HeaderRel outer parent) {r : Role} {key : String} (hr : RoleRel r key)
    (owner : Handle) :
    body ⟨owner, outer.tag, r, s⟩ info.tag ⦃ got => got =
      (n.kind == .block && (parent.kind.callable && key == "body")) ⦄ := by
  rw [body]
  simp only [block_eq, jump.callable_eq, hdr.tag, seen.tag, Std.bind_ok,
    label_eq hr 21#usize "body" rfl]
  cases n.kind == .block <;> cases parent.kind.callable <;> exact (WP.spec_ok _).mpr rfl

private theorem listed_spec {info outer : Header} (hdr : HeaderRel info n) {parent : Full.Node}
    (seen : HeaderRel outer parent) {r : Role} {key : String} (hr : RoleRel r key)
    (owner : Handle) :
    listed ⟨owner, outer.tag, r, s⟩ info.tag ⦃ got => got =
      (key == "statements" &&
        (Full.executableStatement n.kind && Full.Declares.container parent.kind)) ⦄ := by
  rw [listed, ← label_eq hr 0#usize "statements" rfl]
  simp only [executable_eq, container_eq, hdr.tag, seen.tag, Std.bind_ok]
  by_cases on : r = 0#usize
  · simp only [on, ↓reduceIte, decide_true, Bool.true_and]
    cases Full.executableStatement n.kind <;> exact (WP.spec_ok _).mpr rfl
  · simp only [on, ↓reduceIte, decide_false, Bool.false_and]
    exact (WP.spec_ok _).mpr rfl

private theorem placed_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) {k : Handle} {a : Full.Ancestor}
    {up : List Full.Ancestor} (eq : Full.CheckCursor.path fs = a :: up)
    (present : At (specSource src) x k a.parent) {outer : Header}
    (seen : HeaderRel outer a.parent) {r : Role} (hr : RoleRel r a.role) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    placed src x h info ⟨k, outer.tag, r, s⟩ ⦃ r => Found r
      (Full.Declares.place env n a up) ⦄ := by
  rw [placed, Full.Declares.place]
  apply WP.spec_bind (body_spec hdr seen hr k)
  rintro _ rfl
  cases n.kind == .block && (a.parent.kind.callable && a.role == "body") with
  | true =>
    have head : info.span.start.val = n.span.start := congrArg Span.start hdr.span
    simp only [↓reduceIte, ← head]
    apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
    intro word eq
    rw [← eq]
    cases word with
    | none => exact (WP.spec_ok _).mpr .none
    | some => exact report_spec (marks.emit_implementation_spec _ _ rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (listed_spec hdr seen hr k)
    rintro _ rfl
    rcases Bool.eq_false_or_eq_true (a.role == "statements" &&
      (Full.executableStatement n.kind && Full.Declares.container a.parent.kind)) with on | off
    · simp only [on, ↓reduceIte]
      have inner := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp on).2).2
      exact statement_spec all present inner hdr env bytes kind
    · simp only [off, Bool.false_eq_true, ↓reduceIte, assignment_eq, hdr.tag, Std.bind_ok]
      cases n.kind == .exportAssignment with
      | true => exact exported_spec all node env bytes kind
      | false =>
        have last := initial_spec all node path hdr env bytes kind
        rw [eq] at last
        exact last

private theorem inside_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    inside src x h info s ⦃ r => Found r
      (Full.Declares.inside env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [inside]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got found
  have last := fun {k : Handle} {a : Full.Ancestor} {up : List Full.Ancestor}
    (eq : Full.CheckCursor.path fs = a :: up) (present : At (specSource src) x k a.parent)
    {outer : Header} (seen : HeaderRel outer a.parent) {r : Role} (hr : RoleRel r a.role) =>
      placed_spec all node path hdr eq present seen hr env bytes kind
  generalize Full.CheckCursor.path fs = up at found last ⊢
  cases up with
  | nil =>
    cases found
    exact (WP.spec_ok _).mpr .none
  | cons a up =>
    obtain ⟨parent, label⟩ := a
    cases found with
    | @some frame _ _ present hr =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨outer, rfl, seen⟩
      rw [Full.Declares.inside]
      apply WP.spec_bind (redundant_spec all node seen)
      intro got eq
      rw [← eq]
      cases got with
      | some => exact report_spec (marks.emit_redundant_spec _ _ rfl)
      | none => exact last rfl present seen hr

theorem check_ambient_check_ready (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_ambient_check src x h info s ⦃ r => Found r
      (Full.ChoiceAmbientCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.ambientIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Declares.ambient_eq, check_ambient_check, Full.Declares.ambientSteps]
  simp only [source_file_eq, hdr.tag, Std.bind_ok, signatures.ambient_eq hdr]
  by_cases on : n.kind = .sourceFile
  · simp only [beq_iff_eq.mpr on, ↓reduceIte]
    exact root_spec all node on env bytes kind
  · simp only [beq_eq_false_iff_ne.mpr on, Bool.false_eq_true, ↓reduceIte]
    cases n.flags.ambient with
    | false => exact (WP.spec_ok _).mpr .none
    | true => exact inside_spec all node path hdr env bytes kind

theorem check_ambient_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_ambient_check src x h info s ⦃ r => Found r
      (Full.ChoiceAmbientCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_ambient_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.ambient_check
