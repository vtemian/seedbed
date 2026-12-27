import Proofs.TypeScript.Check.FullChoiceObjectCheckMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullObjectSeen
import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullWritePath
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.object_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)
open property_key

private abbrev Found := Reports Full.ChoiceObjectCheck.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem object_eq (t : Tag) : object t = ok (t.view == .objectLiteralExpression) := by
  cases t <;> rfl

theorem data_eq (t : Tag) : data t = ok t.view.dataProperty := by
  cases t <;> rfl

inductive Entered (src : Slice U8) :
    Option (Entry × text.Span) → Option ((List Nat × Full.Kind) × Span) → Prop
  | none : Entered src none none
  | some {e at_ want span} (same : Matches src e want) (spot : specSpan at_ = span) :
      Entered src (some (e, at_)) (some (want, span))

def entered (bytes : Source) (p : Full.Node) : Option ((List Nat × Full.Kind) × Span) :=
  (p.atRole "name").bind fun title =>
    (title.propertyKey bytes).map fun key => ((key, p.kind), title.span)

theorem entry_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n) :
    entry src x h ⦃ r => Entered src r (entered (specSource src) n) ⦄ := by
  rw [entry, entered]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  dsimp only
  apply WP.spec_bind (roles.first_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key title present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨label, rfl, above⟩
    rw [Option.bind_some]
    apply WP.spec_bind (property_key_spec all present above)
    intro word valid
    generalize title.propertyKey (specSource src) = spelled at valid ⊢
    cases valid with
    | none => exact (WP.spec_ok _).mpr .none
    | some reads =>
      apply WP.spec_bind (fingerprint_spec reads)
      intro print_ eq
      rw [sort_eq, hdr.tag]
      apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
      rintro _ rfl
      exact (WP.spec_ok _).mpr (.some ⟨reads, eq, rfl⟩ above.span)

private theorem step_eq (bytes : Source) (seen : List (List Nat × Full.Kind)) (p : Full.Node)
    (rest : List Full.Node) :
    Full.firstDuplicate bytes seen (p :: rest) =
      match entered bytes p with
      | none => Full.firstDuplicate bytes seen rest
      | some (want, span) =>
        match Full.collision want.2 (picked want.1 seen) with
        | some issue => some (issue, span)
        | none => Full.firstDuplicate bytes (want :: seen) rest := by
  rw [Full.firstDuplicate, entered]
  cases p.atRole "name" with
  | none => rfl
  | some title =>
    rw [Option.bind_some]
    dsimp only
    cases title.propertyKey bytes <;> rfl

private theorem emitted (clash : Clash) (at_ : text.Span) (want : Span)
    (eq : specSpan at_ = want) :
    report clash at_ ⦃ i => Found (some i) (some (label clash, want)) ⦄ := by
  cases clash with
  | Data => exact marks.emit_duplicate_data_spec _ _ eq
  | Method => exact marks.emit_duplicate_method_spec _ _ eq
  | Accessor => exact marks.emit_duplicate_accessor_spec _ _ eq
  | Conflict => exact marks.emit_conflict_spec _ _ eq

private theorem duplicate_loop_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {slot : Usize}
    (position : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "properties")
    (seen : alloc.vec.Vec Entry) (want : List (List Nat × Full.Kind))
    (same : List.Forall₂ (Matches src) seen.val want) (i : Usize)
    (few : seen.val.length ≤ i.val) :
    duplicate_loop i src x h slot seen ⦃ r => Found r (Full.firstDuplicate (specSource src)
      want.reverse ((n.childrenAt "properties").drop i.val)) ⦄ := by
  rw [duplicate_loop]
  apply WP.spec_bind (roles.child_room_spec all node position i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt "properties")[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr .none
  | @some key m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room key rfl
    rw [List.drop_eq_getElem_cons inside, eq, step_eq]
    have next_ : (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
      clear * - fits
      step as ⟨j, move⟩
      exact move
    apply WP.spec_bind (entry_spec all present)
    intro got reading
    generalize entered (specSource src) m = answer at reading ⊢
    cases reading with
    | none =>
      apply WP.spec_bind next_
      intro j move
      dsimp only
      rw [← move]
      exact duplicate_loop_spec all node position seen want same j (by scalar_tac)
    | @some e at_ now span fresh spot =>
      dsimp only
      have held : List.Forall₂ (Matches src) (alloc.vec.Vec.deref seen).val want := by
        simpa [alloc.vec.Vec.deref] using same
      apply WP.spec_bind (earlier_spec held fresh)
      intro prior sees
      rw [fresh.sort]
      apply WP.spec_bind (collision_spec sees now.2)
      intro hit eq
      rw [← eq]
      cases hit with
      | some clash => exact report_spec (emitted clash at_ span spot)
      | none =>
        have pushed : alloc.vec.Vec.push seen e ⦃ out => out.val = seen.val ++ [e] ⦄ := by
          clear * - fits few
          step as ⟨out, eq⟩
          exact eq
        apply WP.spec_bind pushed
        intro out grown
        apply WP.spec_bind next_
        intro j move
        dsimp only [Option.map_none]
        have joined : List.Forall₂ (Matches src) out.val (want ++ [now]) := by
          rw [grown]
          exact List.rel_append same (.cons fresh .nil)
        have again := duplicate_loop_spec all node position out _ joined j (by
          rw [grown, List.length_append, move]
          exact Nat.succ_le_succ few)
        rw [List.reverse_append, move] at again
        exact again
termination_by (n.childrenAt "properties").length - i.val
decreasing_by all_goals scalar_decr_tac

theorem check_object_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_object_check src x h info s ⦃ r => Found r
      (Full.ChoiceObjectCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.duplicateIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_object_check, Full.duplicateIssue, bytes]
  simp only [object_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .objectLiteralExpression with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (roles.locate_spec (key := 96#usize) (role := "properties") all incoming rfl)
    intro got found
    cases found with
    | none absent =>
      rw [(Full.CheckView.absence _ _ absent).1]
      apply (WP.spec_ok _).mpr
      cases Full.assignmentPath (Full.CheckCursor.path fs) <;> exact .none
    | some position =>
      apply WP.spec_bind (write.path.assigned_spec all path)
      rintro _ rfl
      cases Full.assignmentPath (Full.CheckCursor.path fs) with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        exact duplicate_loop_spec all incoming position (alloc.vec.Vec.new Entry) [] .nil
          0#usize (Nat.le_refl _)

theorem check_object_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs) :
    check_object_check src x h info s ⦃ r => Found r
      (Full.ChoiceObjectCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_object_check_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.object_check
