import Proofs.TypeScript.Check.FullChoiceAttributeCheckMarks
import Proofs.TypeScript.Check.FullChoiceImportArgumentBody
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullOperand
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckAttributeSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.attribute_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceAttributeCheck.group

private def Site.of : Full.Kind → Site
  | .callExpression => .Call
  | .importAttribute => .Entry
  | .importAttributes => .List
  | _ => .Other

private theorem site_eq (t : Tag) : site t = ok (.of t.view) := by
  cases t <;> simp only [site, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem template_eq (t : Tag) :
    template t = ok (t.view == .noSubstitutionTemplateLiteral) := by
  cases t <;> rfl

private theorem import_type_eq (t : Tag) : import_type t = ok (t.view == .importType) := by
  cases t <;> rfl

private theorem object_eq (t : Tag) : object t = ok (t.view == .objectLiteralExpression) := by
  cases t <;> rfl

private theorem assignment_eq (t : Tag) :
    assignment t = ok (t.view == .propertyAssignment) := by
  cases t <;> rfl

private theorem identifier_eq (t : Tag) : identifier t = ok (t.view == .identifier) := by
  cases t <;> rfl

private theorem exporting_eq (t : Tag) : exporting t = ok (t.view == .exportDeclaration) := by
  cases t <;> rfl

private theorem importing_eq (t : Tag) : importing t = ok (t.view == .importDeclaration) := by
  cases t <;> rfl

private theorem clause_eq (t : Tag) : clause t = ok (t.view == .importClause) := by
  cases t <;> rfl

private theorem literal_eq (t : Tag) : literal t = ok (Full.Attributes.literal t.view) := by
  rw [literal, text_eq, Std.bind_ok, template_eq, Full.Attributes.literal]
  cases t.view == .stringLiteral <;> rfl

private theorem asserted_eq (k : Option token.TokenKind) :
    asserted k = ok (k.map specTokenKind == some .kwAssert) := by
  cases k with
  | none => rfl
  | some word => cases word <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem says_spec {info : Header} (hdr : HeaderRel info n)
    (on : Full.Attributes.literal n.kind = true) (word : Slice U8) (expected : String)
    (same : specSource word = Initial.ascii expected) :
    «says» src info word ⦃ r => r = Full.Attributes.says (specSource src) n expected ⦄ := by
  rw [«says», text_eq, hdr.tag, Std.bind_ok, Full.Attributes.says, ← same]
  by_cases quoted : n.kind = .stringLiteral
  · have key := (Full.SourceKey.text_key (specSource src) (n := n) (mode := .quoted)
      (by rw [quoted]; rfl)).2
    rw [beq_iff_eq.mpr quoted, key, ← hdr.span]
    exact check_keys.spells_spec src info.span .Quoted word
  · rw [Full.Attributes.literal, beq_eq_false_iff_ne.mpr quoted, Bool.false_or, beq_iff_eq] at on
    have key := (Full.SourceKey.text_key (specSource src) (n := n) (mode := .template)
      (by rw [on]; rfl)).2
    rw [beq_eq_false_iff_ne.mpr quoted, key, ← hdr.span]
    exact check_keys.spells_spec src info.span .Template word

def Mode.view : Mode → Full.Attributes.Mode
  | .Valid => .valid
  | .Plain => .plain
  | .Count => .count
  | .Key at_ => .key (specSpan at_)
  | .Value at_ => .value (specSpan at_)

private theorem chosen_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    chosen src x h ⦃ r => r.view = Full.Attributes.chosen (specSource src) n ⦄ := by
  rw [chosen, Full.Attributes.chosen]
  apply WP.spec_bind (roles.read_spec (key := 77#usize) (role := "value") all node rfl)
  intro got found
  generalize n.atRole "value" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info value hdr =>
    dsimp only
    rw [literal_eq, hdr.tag, Std.bind_ok]
    cases on : Full.Attributes.literal value.kind with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte, lift, Std.bind_ok]
      apply WP.spec_bind (says_spec hdr on (Array.to_slice (Array.make 6#usize
        [105#u8, 109#u8, 112#u8, 111#u8, 114#u8, 116#u8])) "import" rfl)
      rintro _ rfl
      cases Full.Attributes.says (specSource src) value "import" with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        apply WP.spec_bind (says_spec hdr on (Array.to_slice (Array.make 7#usize
          [114#u8, 101#u8, 113#u8, 117#u8, 105#u8, 114#u8, 101#u8])) "require" rfl)
        rintro _ rfl
        cases Full.Attributes.says (specSource src) value "require" with
        | true => exact (WP.spec_ok _).mpr rfl
        | false => exact (WP.spec_ok _).mpr (congrArg Full.Attributes.Mode.value hdr.span)

private theorem single_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    single src x h ⦃ r => r.view = Full.Attributes.single (specSource src) n ⦄ := by
  rw [single, Full.Attributes.single]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info value hdr =>
    dsimp only
    rw [literal_eq, hdr.tag, Std.bind_ok]
    cases on : Full.Attributes.literal value.kind with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte, lift, Std.bind_ok]
      apply WP.spec_bind (says_spec hdr on (Array.to_slice (Array.make 15#usize
        [114#u8, 101#u8, 115#u8, 111#u8, 108#u8, 117#u8, 116#u8, 105#u8, 111#u8, 110#u8, 45#u8,
          109#u8, 111#u8, 100#u8, 101#u8])) "resolution-mode" rfl)
      rintro _ rfl
      cases Full.Attributes.says (specSource src) value "resolution-mode" with
      | true => exact chosen_spec all node
      | false => exact (WP.spec_ok _).mpr (congrArg Full.Attributes.Mode.key hdr.span)

private theorem mode_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (on : n.kind = .importAttributes) :
    mode src x h ⦃ r => r.view = Full.Attributes.mode (specSource src) n ⦄ := by
  have pos : (n.kind.layout.map Full.Slot.name)[(1#usize).val]? = some "elements" := by
    rw [on]
    rfl
  rw [mode, Full.Attributes.mode]
  apply WP.spec_bind (roles.child_room_spec all node pos 0#usize)
  rintro first ⟨left, _⟩
  have second := roles.child_room_spec all node pos 1#usize
  generalize n.childrenAt "elements" = xs at left second ⊢
  cases xs with
  | nil =>
    cases left
    exact (WP.spec_ok _).mpr rfl
  | cons entry rest =>
    cases left with
    | some present =>
      apply WP.spec_bind second
      rintro got ⟨right, _⟩
      cases rest with
      | nil =>
        cases right
        exact single_spec all present
      | cons _ _ =>
        cases right with
        | some _ => exact (WP.spec_ok _).mpr rfl

private theorem valid_eq (m : Mode) : valid m = ok m.view.isValid := by
  cases m <;> rfl

private theorem type_only_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (t : Tag) (tag : t.view = n.kind) :
    type_only x h t ⦃ r => r = n.typeOnlyModule ⦄ := by
  rw [type_only, exporting_eq, importing_eq, tag, Std.bind_ok, Std.bind_ok]
  by_cases out : n.kind = .exportDeclaration
  · rw [beq_iff_eq.mpr out, Full.type_module_eq n out]
    exact module_placement.flag_spec all node 1#usize
  · rw [beq_eq_false_iff_ne.mpr out]
    by_cases on : n.kind = .importDeclaration
    · rw [beq_iff_eq.mpr on, Full.type_import_eq n on]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.first_spec (key := 50#usize) (role := "importClause") all node rfl)
      intro got found
      generalize n.atRole "importClause" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some key entry present =>
        dsimp only
        rw [type_clause, Option.any_some]
        apply WP.spec_bind (all.header present)
        rintro _ ⟨info, rfl, hdr⟩
        dsimp only
        rw [clause_eq, hdr.tag, Std.bind_ok]
        cases entry.kind == .importClause with
        | false => exact (WP.spec_ok _).mpr rfl
        | true => exact module_placement.flag_spec all present 0#usize
    · rw [beq_eq_false_iff_ne.mpr on]
      refine (WP.spec_ok _).mpr ?_
      obtain ⟨span, k, fs', flags⟩ := n
      change k ≠ .exportDeclaration at out
      change k ≠ .importDeclaration at on
      cases k <;> first | contradiction | rfl

private theorem located {k : Alternative .attribute_check} {emit : text.Span → Result Issue}
    (emits : ∀ (at_ : text.Span) (m : Span), specSpan at_ = m →
      emit at_ ⦃ i => Found (some i) (some (k, m)) ⦄) {o : Option text.Span}
    {want : Option Span} (eq : o.map specSpan = want) :
    (match o with
      | none => ok none
      | some span => do
        let i ← emit span
        ok (some i)) ⦃ r => Found r (want.map fun at_ => (k, at_)) ⦄ := by
  subst want
  cases o with
  | none => exact (WP.spec_ok _).mpr .none
  | some span => exact report_spec (emits span _ rfl)

private theorem overridden_spec (m : Mode) (span : text.Span) (want : Span)
    (eq : specSpan span = want) :
    overridden m span ⦃ r => Found r (m.view.issue want) ⦄ := by
  rw [overridden.eq_def]
  cases m with
  | Valid => exact (WP.spec_ok _).mpr .none
  | Plain => exact (WP.spec_ok _).mpr .none
  | Count => exact report_spec (marks.emit_count_spec _ _ eq)
  | Key at_ => exact report_spec (marks.emit_key_spec _ _ rfl)
  | Value at_ => exact report_spec (marks.emit_mode_spec _ _ rfl)

private theorem listed_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (on : n.kind = .importAttributes)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    {info : Header} (hdr : HeaderRel info n) :
    listed src x h info s ⦃ r =>
      Found r (Full.Attributes.listed env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [listed, Full.Attributes.listed, bytes]
  apply WP.spec_bind (signatures.owner_spec path)
  intro got found
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some _ owner present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨outer, rfl, above⟩
    apply WP.spec_bind (mode_spec all node on)
    intro m same
    apply WP.spec_bind (type_only_spec all present outer.tag above.tag)
    rintro _ rfl
    have tail (typed : Bool) : (do
        let o2 ← site.token x h
        let b ← asserted o2
        if b then do
          let o3 ← operand.token_at src x info.span.start
          match o3 with
          | none => ok none
          | some span => do
            let i ← marks.emit_obsolete span
            ok (some i)
        else do
          let b1 ← import_type outer.tag
          if b1 then overridden m info.span
          else if typed then do
            let i ← marks.emit_type_only info.span
            ok (some i)
          else do
            let b2 ← valid m
            if b2 then do
              let i ← marks.emit_value_only info.span
              ok (some i)
            else ok none) ⦃ r => Found r
        (if n.slotToken 0 == some .kwAssert then
          (Full.OperandCheck.tokenAt env n.span.start).map fun at_ =>
            (⟨"obsolete", by decide⟩, at_)
        else if owner.kind == .importType then m.view.issue n.span
        else if typed then some (⟨"type_only", by decide⟩, n.span)
        else if m.view.isValid then some (⟨"value_only", by decide⟩, n.span)
        else none) ⦄ := by
      apply WP.spec_bind (site.word_spec all node)
      intro word eq
      rw [asserted_eq, eq, Std.bind_ok]
      cases n.slotToken 0 == some .kwAssert with
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
        intro at_ eq
        rw [show info.span.start.val = n.span.start from congrArg Span.start hdr.span] at eq
        exact located marks.emit_obsolete_spec eq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, import_type_eq, above.tag, valid_eq,
          Std.bind_ok]
        cases owner.kind == .importType with
        | true => exact overridden_spec m info.span _ hdr.span
        | false =>
          cases typed with
          | true => exact report_spec (marks.emit_type_only_spec _ _ hdr.span)
          | false =>
            cases m.view.isValid with
            | true => exact report_spec (marks.emit_value_only_spec _ _ hdr.span)
            | false => exact (WP.spec_ok _).mpr .none
    rw [Option.bind_some]
    dsimp only
    rw [← same]
    cases owner.typeOnlyModule with
    | false => exact tail false
    | true =>
      have last := tail true
      simp only [valid_eq, Std.bind_ok, ↓reduceIte, Bool.true_and] at last ⊢
      cases m.view.isValid with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact last

private theorem entry_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    entry src x h s ⦃ r =>
      Found r (Full.Attributes.entry env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [entry, Full.Attributes.entry]
  apply WP.spec_bind (signatures.parent_spec path 1#usize)
  intro got found
  rw [List.head?_drop, show (1#usize).val = 1 from rfl] at found
  generalize (Full.CheckCursor.path fs)[1]?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some _ owner present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨outer, rfl, above⟩
    rw [Option.bind_some]
    simp only [import_type_eq, above.tag, Std.bind_ok]
    cases owner.kind == .importType with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.first_spec (key := 77#usize) (role := "value") all node rfl)
      intro got found
      generalize n.atRole "value" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | @some key value child =>
        apply WP.spec_bind (all.header child)
        rintro _ ⟨info, rfl, hdr⟩
        rw [Option.bind_some]
        simp only [text_eq, hdr.tag, Std.bind_ok]
        cases value.kind == .stringLiteral with
        | true => exact (WP.spec_ok _).mpr .none
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (operand.span_spec src all child env bytes kind)
          intro at_ eq
          exact located marks.emit_string_spec eq

private theorem assert_name_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    assert_name src x h ⦃ r => r.map specSpan =
      Full.Attributes.assertName (specSource src) n ⦄ := by
  rw [assert_name, Full.Attributes.assertName]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [assignment_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .propertyAssignment with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some title nm label =>
      rw [Option.bind_some]
      dsimp only
      rw [identifier_eq, label.tag, Std.bind_ok, Full.Node.identifierIs]
      rcases Bool.eq_false_or_eq_true (nm.kind == .identifier) with on | on
      case inr =>
        simp only [on, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact (WP.spec_ok _).mpr rfl
      case inl =>
        simp only [on, ↓reduceIte, lift, Std.bind_ok, Bool.true_and]
        rw [← label.span]
        let word := Array.to_slice (Array.make 6#usize
          [97#u8, 115#u8, 115#u8, 101#u8, 114#u8, 116#u8])
        have same : specSource word = Initial.ascii "assert" := by rfl
        rw [← same]
        apply WP.spec_bind (check_keys.spells_spec src title.span .Scalar word)
        rintro _ rfl
        change (if (replayName (specSource src) (specSpan title.span).start
          (specSpan title.span).stop == some (specSource word)) = true then _ else _) ⦃ _ ⦄
        cases replayName (specSource src) (specSpan title.span).start
            (specSpan title.span).stop == some (specSource word) <;>
          exact (WP.spec_ok _).mpr rfl

private def scanLoop (src : Slice U8) (x : SourceFile) (h : Handle) :
    ListLoop Unit (Option text.Span) where
  run i _ := first_assert_loop i src x h
  done _ _ := ok none
  body i _ k := do
    let o ← assert_name src x k
    match o with
    | none =>
      let j ← i + 1#usize
      first_assert_loop j src x h
    | some _ => ok o

private theorem unroll (src : Slice U8) (x : SourceFile) (h : Handle) :
    (scanLoop src x h).Unroll x h 0#usize := by
  intro i st
  simp only [scanLoop]
  rw [first_assert_loop]
  rfl

private theorem first_assert_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (on : n.kind = .objectLiteralExpression) :
    first_assert src x h ⦃ r => r.map specSpan =
      (n.childrenAt "properties").findSome? (Full.Attributes.assertName (specSource src)) ⦄ := by
  rw [first_assert]
  have pos : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "properties" := by
    rw [on]
    rfl
  let goal := (n.childrenAt "properties").findSome? (Full.Attributes.assertName (specSource src))
  refine ListLoop.correct (scanLoop src x h) all node pos (unroll src x h)
    (fun _ _ ps => ps.findSome? (Full.Attributes.assertName (specSource src)) = goal)
    (fun r => r.map specSpan = goal) ?_ ?_ 0#usize () rfl
  · intro i st eq
    exact (WP.spec_ok _).mpr eq
  · intro i st k v vs eq present room again
    simp only [scanLoop]
    rw [List.findSome?_cons] at eq
    apply WP.spec_bind (assert_name_spec all present)
    intro got same
    rw [← same] at eq
    cases got with
    | some at_ => exact (WP.spec_ok _).mpr eq
    | none =>
      dsimp only
      step as ⟨j, move⟩
      exact again j () move eq

private theorem called_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) :
    called src x h ⦃ r => Found r (Full.Attributes.called env n) ⦄ := by
  rw [called, Full.Attributes.called, bytes]
  apply WP.spec_bind (roles.locate_spec (key := 13#usize) (role := "arguments") all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1]
    exact (WP.spec_ok _).mpr .none
  | some position =>
    apply WP.spec_bind (roles.child_room_spec all node position 1#usize)
    rintro got ⟨found, _⟩
    rw [show (1#usize).val = 1 from rfl] at found
    generalize (n.childrenAt "arguments")[1]? = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key options present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      rw [Option.bind_some]
      simp only [object_eq, hdr.tag, Std.bind_ok]
      by_cases on : options.kind = .objectLiteralExpression
      · rw [beq_iff_eq.mpr on]
        simp only [↓reduceIte]
        apply WP.spec_bind (import_argument.target_spec all node)
        rintro _ rfl
        cases (n.atRole "expression").any (Full.importTarget (specSource src)) with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (first_assert_spec all present on)
          intro at_ eq
          exact located marks.emit_obsolete_spec eq
      · rw [beq_eq_false_iff_ne.mpr on]
        exact (WP.spec_ok _).mpr .none

theorem check_attribute_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_attribute_check src x h info s ⦃ r => Found r
      (Full.ChoiceAttributeCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.attributeIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_attribute_check, Full.Attributes.steps_eq, Full.Attributes.steps]
  simp only [site_eq, hdr.tag, Std.bind_ok]
  by_cases a : n.kind = .callExpression
  · rw [a]
    exact called_spec all incoming env bytes
  · by_cases b : n.kind = .importAttribute
    · rw [b]
      exact entry_spec all incoming path env bytes kind
    · by_cases c : n.kind = .importAttributes
      · have last := listed_spec all incoming c path env bytes kind hdr
        rw [c]
        exact last
      · have other : Site.of n.kind = .Other := by
          generalize n.kind = k at a b c
          cases k <;> first | contradiction | rfl
        rw [other, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
          beq_eq_false_iff_ne.mpr c]
        exact (WP.spec_ok _).mpr .none

theorem check_attribute_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_attribute_check src x h info s ⦃ r => Found r
      (Full.ChoiceAttributeCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_attribute_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.attribute_check
