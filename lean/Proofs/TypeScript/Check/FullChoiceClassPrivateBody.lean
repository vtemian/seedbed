import Proofs.TypeScript.Check.FullChoiceClassPrivateMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModifiers
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckPrivateSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.class_private

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceClassPrivate.group

def Sort.view : «Sort» → Full.Kind
  | .Method => .methodDeclaration
  | .Getter => .getAccessor
  | .Setter => .setAccessor
  | .Field => .propertyDeclaration

private def choose : Full.Kind → Option «Sort»
  | .methodDeclaration => some .Method
  | .getAccessor => some .Getter
  | .setAccessor => some .Setter
  | .propertyDeclaration => some .Field
  | _ => none

private theorem classify_eq (t : Tag) : classify t = ok (choose t.view) := by
  cases t <;> simp only [classify, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem choose_member (k : Full.Kind) :
    Full.Privates.member k = (choose k).isSome := by
  cases k <;> rfl

theorem member_spec (t : Tag) :
    classify t ⦃ r => core.option.Option.is_some r = Full.Privates.member t.view ⦄ := by
  rw [classify_eq, choose_member]
  exact (WP.spec_ok _).mpr rfl

private theorem choose_view (k : Full.Kind) : (choose k).all (fun s => s.view == k) = true := by
  cases k <;> rfl

private theorem compatible_eq (a b : «Sort») :
    compatible a b = ok (Full.compatiblePrivate a.view b.view) := by
  cases a <;> cases b <;> rfl

theorem private_eq (t : Tag) : «private» t = ok (t.view == .privateIdentifier) := by
  cases t <;> rfl

theorem class_eq (t : Tag) : «class» t = ok t.view.classLike := by
  cases t <;> rfl

structure Matches (src : Slice U8) (e : Entry) (want : Full.Privates.Entry) : Prop where
  key : e.key.Reads src want.key
  span : specSpan e.span = want.span
  fixed : e.fixed = want.fixed
  kind : e.sort.view = want.kind

inductive Reading (src : Slice U8) : Option Entry → Option Full.Privates.Entry → Prop
  | none : Reading src none none
  | some {e want} (same : Matches src e want) : Reading src (some e) (some want)

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem entry_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n) :
    entry src x h ⦃ r => Reading src r (Full.Privates.entry (specSource src) n) ⦄ := by
  rw [entry, Full.Privates.entry]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [classify_eq, hdr.tag, Std.bind_ok, choose_member]
  have view := choose_view n.kind
  generalize choose n.kind = chosen at view ⊢
  cases chosen with
  | none => exact (WP.spec_ok _).mpr .none
  | some sort =>
    have same : sort.view = n.kind := beq_iff_eq.mp view
    simp only [Option.isSome_some, ↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key nm title =>
      simp only [private_eq, title.tag, Std.bind_ok, Option.bind_some]
      cases nm.kind == .privateIdentifier with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        simp only [↓reduceIte]
        rw [← title.span]
        apply WP.spec_bind (check_keys.read_spec src key.span .Private)
        intro word valid
        change check_keys.Valid src word (replayName (specSource src)
          ((specSpan key.span).start + 1) (specSpan key.span).stop) at valid
        generalize replayName (specSource src) ((specSpan key.span).start + 1)
          (specSpan key.span).stop = spelled at valid ⊢
        cases valid with
        | none => exact (WP.spec_ok _).mpr .none
        | some reads =>
          apply WP.spec_bind (modifiers.collect_spec all node)
          intro seen eq
          have fixed : core.option.Option.is_some seen.in_static = n.hasModifier .staticKeyword := by
            change seen.in_static.isSome = _
            have spot := congrArg Full.Modifiers.Seen.inStatic eq
            change seen.in_static.map specSpan = _ at spot
            rw [← Option.isSome_map (f := specSpan), spot]
            exact (Full.Modifiers.has_spot _ _).symm.trans (modifiers.has_reverse _ _)
          exact (WP.spec_ok _).mpr (.some ⟨reads, rfl, fixed, same⟩)

private theorem conflict_spec {a b : Entry} {prior next : Full.Privates.Entry}
    (l : Matches src a prior) (r : Matches src b next) :
    conflict src a b ⦃ hit => hit = Full.Privates.conflict prior next ⦄ := by
  rw [conflict, Full.Privates.conflict]
  apply WP.spec_bind (check_keys.equal_spec l.key r.key)
  rintro _ rfl
  simp only [compatible_eq, l.kind, r.kind, l.fixed, r.fixed, Std.bind_ok]
  cases prior.key == next.key <;> cases prior.fixed <;> cases next.fixed <;>
    cases Full.compatiblePrivate prior.kind next.kind <;> exact (WP.spec_ok _).mpr rfl

private theorem take_reverse {α : Type} (xs : List α) {i j : Nat} (inside : j < xs.length)
    (eq : i = j + 1) : (xs.take i).reverse = xs[j] :: (xs.take j).reverse := by
  rw [eq, List.take_succ_eq_append_getElem inside, List.reverse_append]
  rfl

private theorem earlier_spec (all : Complete (specSource src) x) {group : Members}
    (node : At (specSource src) x group.owner n)
    (position : (n.kind.layout.map Full.Slot.name)[group.slot.val]? = some "members")
    {next : Entry} {want : Full.Privates.Entry} (same : Matches src next want)
    (i : Usize) (fits : i.val ≤ (n.childrenAt "members").length) :
    earlier_loop src x group i next ⦃ r => r = Full.Privates.earlier (specSource src)
      ((n.childrenAt "members").take i.val).reverse want ⦄ := by
  rw [earlier_loop]
  split
  next more =>
    step as ⟨j, move⟩
    have inside : j.val < (n.childrenAt "members").length := by scalar_tac
    rw [take_reverse _ inside (by scalar_tac), Full.Privates.earlier]
    apply WP.spec_bind (roles.child_room_spec all node position j)
    rintro r ⟨rel, _⟩
    rw [List.getElem?_eq_getElem inside] at rel
    generalize (n.childrenAt "members")[j.val] = m at rel ⊢
    have again := earlier_spec all node position same j (by scalar_tac)
    cases rel with
    | some present =>
      apply WP.spec_bind (entry_spec all present)
      intro got reading
      generalize Full.Privates.entry (specSource src) m = answer at reading ⊢
      cases reading with
      | none => exact again
      | some prior =>
        apply WP.spec_bind (conflict_spec prior same)
        rintro _ rfl
        cases hit : Full.Privates.conflict _ want with
        | false => simpa only [hit, Bool.false_eq_true, ↓reduceIte] using again
        | true =>
          simp only [hit, ↓reduceIte]
          rw [← prior.fixed, ← same.fixed]
          exact (WP.spec_ok _).mpr rfl
  next stop =>
    have zero : i.val = 0 := by scalar_tac
    rw [zero]
    exact (WP.spec_ok _).mpr rfl
termination_by i.val
decreasing_by scalar_decr_tac

private theorem emitted (crossed : Bool) (at_ : text.Span) (want : Span) (eq : specSpan at_ = want) :
    report crossed at_ ⦃ i => Found (some i) (Full.Privates.report crossed want) ⦄ := by
  rw [report]
  cases crossed with
  | true => exact marks.emit_static_instance_spec _ _ eq
  | false => exact marks.emit_duplicate_spec _ _ eq

private theorem scan_spec (all : Complete (specSource src) x) {group : Members}
    (node : At (specSource src) x group.owner n)
    (position : (n.kind.layout.map Full.Slot.name)[group.slot.val]? = some "members")
    (i : Usize) :
    first_conflict_loop i src x group ⦃ r => Found r (Full.Privates.scan (specSource src)
      ((n.childrenAt "members").take i.val).reverse ((n.childrenAt "members").drop i.val)) ⦄ := by
  rw [first_conflict_loop]
  apply WP.spec_bind (roles.child_room_spec all node position i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt "members")[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr .none
  | @some key m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room key rfl
    rw [List.drop_eq_getElem_cons inside, eq, Full.Privates.scan]
    have again : (do
        let j ← i + 1#usize
        first_conflict_loop j src x group) ⦃ r => Found r (Full.Privates.scan (specSource src)
          (m :: ((n.childrenAt "members").take i.val).reverse)
          ((n.childrenAt "members").drop (i.val + 1))) ⦄ := by
      step as ⟨j, move⟩
      rw [← eq, ← take_reverse _ inside move, ← move]
      exact scan_spec all node position j
    apply WP.spec_bind (entry_spec all present)
    intro got reading
    generalize Full.Privates.entry (specSource src) m = answer at reading ⊢
    cases reading with
    | none => exact again
    | @some e want same =>
      simp only [earlier, Option.bind_some]
      apply WP.spec_bind (earlier_spec all node position same i (Nat.le_of_lt inside))
      rintro _ rfl
      cases Full.Privates.earlier (specSource src)
        ((n.childrenAt "members").take i.val).reverse want with
      | none => exact again
      | some crossed => exact report_spec (emitted crossed _ _ same.span)
termination_by (n.childrenAt "members").length - i.val
decreasing_by scalar_decr_tac

theorem check_class_private_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) :
    check_class_private src x h info s ⦃ r => Found r
      (Full.ChoiceClassPrivate.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.privateIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_class_private, Full.Privates.issue_eq, bytes]
  simp only [class_eq, hdr.tag, Std.bind_ok]
  cases n.kind.classLike with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (roles.locate_spec (key := 8#usize) (role := "members") all incoming rfl)
    intro got found
    cases found with
    | none absent =>
      rw [(Full.CheckView.absence _ _ absent).1]
      exact (WP.spec_ok _).mpr .none
    | some position =>
      have done := scan_spec all (group := ⟨h, _⟩) incoming position 0#usize
      exact done

theorem check_class_private_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (_ : (projection (specSource src) x).Path s fs) :
    check_class_private src x h info s ⦃ r => Found r
      (Full.ChoiceClassPrivate.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_class_private_ready (complete_file valid) incoming hdr f.env rfl

end seedbed_typescript.check.class_private
