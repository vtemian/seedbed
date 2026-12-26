import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullChoiceClassMemberCheckMarks
import Proofs.TypeScript.Check.FullMemberFacts
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.PropertyName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.class_member_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)
open property_key

private abbrev Found := Reports Full.ChoiceClassMemberCheck.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private def choose : Full.Kind → Option «Sort»
  | .getAccessor => some .Getter
  | .setAccessor => some .Setter
  | .methodDeclaration | .propertyDeclaration => some .Plain
  | _ => none

private theorem sort_eq (t : Tag) : sort t = ok (choose t.view) := by
  cases t <;> simp only [sort, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def across : «Sort» → Option «Sort» → Bool
  | .Getter, some .Setter => true
  | .Setter, some .Getter => true
  | _, _ => false

private theorem opposite_eq (a : «Sort») (b : Option «Sort») :
    opposite a b = ok (across a b) := by
  cases a <;> rcases b with _ | b <;> first | rfl | (cases b <;> rfl)

private theorem listed_eq (k : Full.Kind) :
    (k.accessor || k == .methodDeclaration || k == .propertyDeclaration) =
      (choose k).isSome := by
  cases k <;> rfl

private def paired : «Sort» → Bool
  | .Plain => false
  | _ => true

private theorem accessor_sort (k : Full.Kind) :
    (choose k).all (fun s => k.accessor == paired s) = true := by
  cases k <;> rfl

private theorem getter_sort (k : Full.Kind) : (choose k).all (fun s => match s with
    | .Getter => k == .getAccessor
    | .Setter => k == .setAccessor
    | .Plain => true) = true := by
  cases k <;> rfl

private theorem getter_across (m : Full.Kind) :
    (m.accessor && m != .getAccessor) = across .Getter (choose m) := by
  cases m <;> rfl

private theorem setter_across (m : Full.Kind) :
    (m.accessor && m != .setAccessor) = across .Setter (choose m) := by
  cases m <;> rfl

private def wanted (so : «Sort») (fixed : Bool) (bytes : Source) (key : Bool × List Nat)
    (m : Full.Node) : Bool :=
  across so (choose m.kind) && m.hasModifier .staticKeyword == fixed &&
    m.memberKey bytes == some key

private def lower : «Sort» → Nat → Nat → Bool
  | .Getter, a, b => decide (a < b)
  | .Setter, a, b => decide (b < a)
  | .Plain, a, b => decide (b < a)

private def verdict (so : «Sort») (n other : Full.Node) (span : Span) :
    Option (Alternative .class_member_check × Span) :=
  if n.hasModifier .abstractKeyword != other.hasModifier .abstractKeyword then
    some (⟨"accessor_abstract", by decide⟩, span)
  else if lower so n.accessLevel other.accessLevel then
    some (⟨"accessor_visibility", by decide⟩, span)
  else none

private def linked (so : «Sort») (bytes : Source) (members : List Full.Node) (n : Full.Node)
    (key : Bool × List Nat) (span : Span) : Option (Alternative .class_member_check × Span) :=
  (members.find? (wanted so (n.hasModifier .staticKeyword) bytes key)).bind fun other =>
    verdict so n other span

private theorem accessor_step {so : «Sort»} {n : Full.Node} {bytes : Source}
    {members : List Full.Node} {key : Bool × List Nat} {span : Span}
    (sorted : choose n.kind = some so) :
    (do
      guard n.kind.accessor
      let other ← members.find? fun m =>
        m.kind.accessor && m.kind != n.kind &&
          m.hasModifier .staticKeyword == n.hasModifier .staticKeyword &&
          m.memberKey bytes == some key
      if n.hasModifier .abstractKeyword != other.hasModifier .abstractKeyword then
        return (⟨"accessor_abstract", by decide⟩, span)
      let (getter, setter) := if n.kind == .getAccessor then (n, other) else (other, n)
      guard (getter.accessLevel < setter.accessLevel)
      return ((⟨"accessor_visibility", by decide⟩ : Alternative .class_member_check), span)) =
      linked so bytes members n key span := by
  have acc := accessor_sort n.kind
  have get := getter_sort n.kind
  rw [sorted] at acc get
  have acc : n.kind.accessor = paired so := beq_iff_eq.mp acc
  rw [acc, linked]
  cases so with
  | Plain =>
    have none_ : members.find? (wanted .Plain (n.hasModifier .staticKeyword) bytes key) = none :=
      List.find?_eq_none.mpr fun m _ yes => by cases yes
    rw [none_]
    rfl
  | Getter =>
    have kind : n.kind = .getAccessor := beq_iff_eq.mp get
    simp only [kind, getter_across]
    change (members.find? (wanted .Getter (n.hasModifier .staticKeyword) bytes key)).bind _ = _
    congr 1
    funext other
    rw [verdict]
    cases n.hasModifier .abstractKeyword != other.hasModifier .abstractKeyword with
    | true => rfl
    | false =>
      rw [show lower .Getter n.accessLevel other.accessLevel =
        decide (n.accessLevel < other.accessLevel) from rfl]
      by_cases less : n.accessLevel < other.accessLevel
      · simp [less, guard]
      · simp [less, guard]
  | Setter =>
    have kind : n.kind = .setAccessor := beq_iff_eq.mp get
    simp only [kind, setter_across]
    change (members.find? (wanted .Setter (n.hasModifier .staticKeyword) bytes key)).bind _ = _
    congr 1
    funext other
    rw [verdict]
    cases n.hasModifier .abstractKeyword != other.hasModifier .abstractKeyword with
    | true => rfl
    | false =>
      rw [show lower .Setter n.accessLevel other.accessLevel =
        decide (other.accessLevel < n.accessLevel) from rfl]
      by_cases less : other.accessLevel < n.accessLevel
      · simp [less, guard]
      · simp [less, guard]

private def problem (bytes : Source) (n : Full.Node) (P : List Full.Ancestor) :
    Option (Alternative .class_member_check × Span) :=
  (choose n.kind).bind fun so => P.head?.bind fun a =>
    if a.parent.kind.classLike then
      (n.memberKey bytes).bind fun key => (n.atRole "name").bind fun title =>
        if !a.parent.flags.ambient && n.hasModifier .staticKeyword &&
            key == (false, Initial.ascii "prototype") then
          some (⟨"prototype", by decide⟩, title.span)
        else linked so bytes (a.parent.childrenAt "members") n key title.span
    else none

private theorem issue_eq (env : Full.CheckEnv) (n : Full.Node) (P : List Full.Ancestor) :
    Full.classPairIssue env ⟨n, P⟩ = problem env.src n P := by
  rw [Full.classPairIssue, problem]
  dsimp only
  rw [listed_eq]
  cases sorted : choose n.kind with
  | none => rfl
  | some so =>
    cases P.head? with
    | none => rfl
    | some a =>
      simp only [Option.isSome_some, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
      cases a.parent.kind.classLike with
      | false => rfl
      | true =>
        cases n.memberKey env.src with
        | none => rfl
        | some key =>
          cases n.atRole "name" with
          | none => rfl
          | some title =>
            simp only [↓reduceIte, Option.bind_some]
            rw [← accessor_step sorted]
            cases !a.parent.flags.ambient && n.hasModifier .staticKeyword &&
              key == (false, Initial.ascii "prototype") <;> rfl

inductive Held : Option modifiers.Seen → Option Full.Node → Prop
  | none : Held none none
  | some {seen m} (facts : seen.Facts m) : Held (some seen) (some m)

private theorem partner_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {member : Member} {own : Full.Node}
    {key : Bool × List Nat} (facts : member.seen.Facts own)
    (reads : member.key.Reads src key) :
    partner src x h member ⦃ r => Held r
      (if wanted member.sort (own.hasModifier .staticKeyword) (specSource src) key n
        then some n else none) ⦄ := by
  rw [partner, wanted]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [sort_eq, opposite_eq, hdr.tag, Std.bind_ok]
  cases across member.sort (choose n.kind) with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (modifiers.facts_spec all node)
    intro seen mine
    simp only [mine.fixed, facts.fixed, Bool.true_and]
    by_cases same : n.hasModifier .staticKeyword = own.hasModifier .staticKeyword
    · rw [ite_eq_left same, beq_iff_eq.mpr same, Bool.true_and]
      apply WP.spec_bind (member_key_spec all node)
      intro got owned
      generalize n.memberKey (specSource src) = value at owned ⊢
      cases owned with
      | none => exact (WP.spec_ok _).mpr .none
      | @some k want valid =>
        apply WP.spec_bind (same_member_spec valid reads)
        rintro _ rfl
        change _ ⦃ r => Held r (if want == key then some n else none) ⦄
        cases want == key with
        | false => exact (WP.spec_ok _).mpr .none
        | true => exact (WP.spec_ok _).mpr (.some mine)
    · rw [ite_eq_right same, beq_eq_false_iff_ne.mpr same, Bool.false_and]
      exact (WP.spec_ok _).mpr .none

private theorem search_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {slot : Usize}
    (position : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "members")
    {member : Member} {own : Full.Node} {key : Bool × List Nat}
    (facts : member.seen.Facts own) (reads : member.key.Reads src key) (i : Usize) :
    search_loop i src x h slot member ⦃ r => Held r
      (((n.childrenAt "members").drop i.val).find?
        (wanted member.sort (own.hasModifier .staticKeyword) (specSource src) key)) ⦄ := by
  rw [search_loop]
  apply WP.spec_bind (roles.child_room_spec all node position i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt "members")[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr .none
  | @some k m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room k rfl
    rw [List.drop_eq_getElem_cons inside, eq, List.find?_cons]
    apply WP.spec_bind (partner_spec all present facts reads)
    intro got held
    cases yes : wanted member.sort (own.hasModifier .staticKeyword) (specSource src) key m with
    | true =>
      rw [yes] at held
      cases held with
      | some mine => exact (WP.spec_ok _).mpr (.some mine)
    | false =>
      rw [yes] at held
      cases held
      have next_ : (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
        clear * - fits
        step as ⟨j, move⟩
        exact move
      apply WP.spec_bind next_
      intro j move
      dsimp only
      rw [← move]
      exact search_spec all node position facts reads j
termination_by (n.childrenAt "members").length - i.val
decreasing_by scalar_decr_tac

private theorem find_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    {member : Member} {own : Full.Node} {key : Bool × List Nat}
    (facts : member.seen.Facts own) (reads : member.key.Reads src key) :
    find src x h member ⦃ r => Held r ((n.childrenAt "members").find?
      (wanted member.sort (own.hasModifier .staticKeyword) (specSource src) key)) ⦄ := by
  rw [find]
  apply WP.spec_bind (roles.locate_spec (key := 8#usize) (role := "members") all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1]
    exact (WP.spec_ok _).mpr .none
  | some position => exact search_spec all node position facts reads 0#usize

private theorem pair_spec {member : Member} {own other : Full.Node} {seen : modifiers.Seen}
    (mine : member.seen.Facts own) (theirs : seen.Facts other) (at_ : text.Span) (want : Span)
    (eq : specSpan at_ = want) :
    pair member seen at_ ⦃ r => Found r (verdict member.sort own other want) ⦄ := by
  rw [pair, verdict, mine.abstract, theirs.abstract]
  cases own.hasModifier .abstractKeyword != other.hasModifier .abstractKeyword with
  | true => exact report_spec (marks.emit_accessor_abstract_spec _ _ eq)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (level_spec mine)
    intro a ha
    apply WP.spec_bind (level_spec theirs)
    intro b hb
    rw [← ha, ← hb]
    have order : hidden member.sort a b ⦃ r => r = lower member.sort a.val b.val ⦄ := by
      cases member.sort <;> exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind order
    rintro _ rfl
    split
    next => exact report_spec (marks.emit_accessor_visibility_spec _ _ eq)
    next => exact (WP.spec_ok _).mpr .none

theorem check_class_member_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_class_member_check src x h info s ⦃ r => Found r
      (Full.ChoiceClassMemberCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.classPairIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_class_member_check, issue_eq, problem, bytes]
  simp only [sort_eq, hdr.tag, Std.bind_ok]
  cases choose n.kind with
  | none => exact (WP.spec_ok _).mpr .none
  | some so =>
    apply WP.spec_bind (signatures.owner_spec path)
    intro got above
    generalize (Full.CheckCursor.path fs).head? = top at above ⊢
    cases top with
    | none =>
      cases above
      exact (WP.spec_ok _).mpr .none
    | some a =>
      change ChildView _ _ got (some a.parent) at above
      cases above with
      | @some owner _ there =>
        apply WP.spec_bind (all.header there)
        rintro _ ⟨outer, rfl, label⟩
        simp only [accessor_check.class_like_eq, label.tag, Std.bind_ok, Option.bind_some]
        cases a.parent.kind.classLike with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (member_key_spec all incoming)
          intro got owned
          generalize n.memberKey (specSource src) = value at owned ⊢
          cases owned with
          | none => exact (WP.spec_ok _).mpr .none
          | @some k key reads =>
            apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
            intro got found
            generalize n.atRole "name" = value at found ⊢
            cases found with
            | none => exact (WP.spec_ok _).mpr .none
            | @some title nm spot =>
              apply WP.spec_bind (modifiers.facts_spec all incoming)
              intro seen facts
              simp only [Option.bind_some, facts.fixed,
                show outer.flags.ambient = a.parent.flags.ambient from
                  congrArg Full.Flags.ambient label.flags]
              have rest : (do
                  let o ← find src x owner ⟨k, so, seen⟩
                  match o with
                  | none => ok none
                  | some other => pair ⟨k, so, seen⟩ other title.span) ⦃ r => Found r
                    (linked so (specSource src) (a.parent.childrenAt "members") n key
                      nm.span) ⦄ := by
                rw [linked]
                apply WP.spec_bind (find_spec all there (member := ⟨k, so, seen⟩) facts reads)
                intro got held
                dsimp only at held
                generalize (a.parent.childrenAt "members").find? _ = answer at held ⊢
                cases held with
                | none => exact (WP.spec_ok _).mpr .none
                | some theirs =>
                  exact pair_spec (member := ⟨k, so, seen⟩) facts theirs _ _ spot.span
              generalize linked so (specSource src) (a.parent.childrenAt "members") n key
                nm.span = answer at rest ⊢
              cases a.parent.flags.ambient with
              | true => exact rest
              | false =>
                cases n.hasModifier .staticKeyword with
                | false => exact rest
                | true =>
                  let word := Array.to_slice (Array.make 9#usize [112#u8, 114#u8, 111#u8, 116#u8,
                    111#u8, 116#u8, 121#u8, 112#u8, 101#u8])
                  have text : specSource word = Initial.ascii "prototype" := by rfl
                  rw [← text]
                  simp only [Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok, Bool.not_false,
                    Bool.true_and]
                  apply WP.spec_bind (public_word_spec reads word)
                  rintro _ rfl
                  cases key == (false, specSource word) with
                  | false => exact rest
                  | true => exact report_spec (marks.emit_prototype_spec _ _ spot.span)

theorem check_class_member_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_class_member_check src x h info s ⦃ r => Found r
      (Full.ChoiceClassMemberCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_class_member_check_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.class_member_check
