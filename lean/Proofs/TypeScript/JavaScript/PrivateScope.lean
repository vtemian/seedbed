import Proofs.TypeScript.Check.FullChoiceClassPrivateBody
import Proofs.TypeScript.Check.FullPrivateName
import Spec.TypeScript.JavaScript.ScopeExamples
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.class_private.scope

open Spec.TypeScript JavaScript
open parser.full check_stack check_view source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame} {frame : Frame} {label : String}
  {key : check_keys.Key} {word : List Nat}

private theorem body_spec (all : Complete (specSource src) x)
    (parent : At (specSource src) x frame.parent n) (role : RoleRel frame.role label) :
    body x frame ⦃ r => r = PrivateScope.body ⟨n, label⟩ ⦄ := by
  simp only [body, PrivateScope.body, site.role_eq role 8#usize "members" rfl, Std.bind_ok]
  cases label == "members" with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (all.header parent)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [class_eq, hdr.tag]
    exact (WP.spec_ok _).mpr rfl

private theorem declares_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (reads : key.Reads src word) :
    declares src x h key ⦃ r => r = PrivateScope.declares (specSource src) word n ⦄ := by
  rw [declares, PrivateScope.declares]
  apply WP.spec_bind (entry_spec all node)
  intro got found
  generalize Full.Privates.entry (specSource src) n = answer at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | some same => exact check_keys.equal_spec same.key reads

private theorem members_loop_spec (all : Complete (specSource src) x) {group : Members}
    (node : At (specSource src) x group.owner n)
    (position : (n.kind.layout.map Full.Slot.name)[group.slot.val]? = some "members")
    (reads : key.Reads src word) (i : Usize) :
    members_loop i src x group key ⦃ r => r =
      ((n.childrenAt "members").drop i.val).any (PrivateScope.declares (specSource src) word) ⦄ := by
  rw [members_loop]
  apply WP.spec_bind (roles.child_room_spec all node position i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt "members")[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr rfl
  | @some k m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room k rfl
    rw [List.drop_eq_getElem_cons inside, eq, List.any_cons]
    apply WP.spec_bind (declares_spec all present reads)
    rintro _ rfl
    cases PrivateScope.declares (specSource src) word m with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨j, move⟩
      rw [← move]
      exact members_loop_spec all node position reads j
termination_by (n.childrenAt "members").length - i.val
decreasing_by scalar_decr_tac

private theorem exposes_spec (all : Complete (specSource src) x)
    (parent : At (specSource src) x frame.parent n) (role : RoleRel frame.role label)
    (reads : key.Reads src word) :
    exposes src x frame key ⦃ r => r = PrivateScope.exposes (specSource src) word ⟨n, label⟩ ⦄ := by
  rw [exposes, PrivateScope.exposes]
  apply WP.spec_bind (body_spec all parent role)
  rintro _ rfl
  cases PrivateScope.body ⟨n, label⟩ with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.locate_spec (key := 8#usize) (role := "members") all parent rfl)
    intro got found
    cases found with
    | none absent =>
      rw [(Full.CheckView.absence _ _ absent).1]
      exact (WP.spec_ok _).mpr rfl
    | some position =>
      exact members_loop_spec all (group := ⟨frame.parent, _⟩) parent position reads 0#usize

private theorem declared_loop_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (reads : key.Reads src word) (i : Usize) :
    declared_loop src x s key i ⦃ r => r =
      PrivateScope.declared (specSource src) word ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [declared_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    apply WP.spec_bind (path.ancestor i)
    rw [List.drop_eq_getElem_cons inside, PrivateScope.declared, List.any_cons,
      List.getElem?_eq_getElem inside]
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor
    intro got found
    cases found with
    | @some frame owner fieldName present role =>
      apply WP.spec_bind (exposes_spec all present role reads)
      rintro _ rfl
      cases PrivateScope.exposes (specSource src) word ⟨owner, fieldName⟩ with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        step as ⟨j, move⟩
        rw [← move]
        exact declared_loop_spec all path reads j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

private theorem declaration_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) {outer : List Full.Ancestor}
    (eq : Full.CheckCursor.path fs = ⟨n, label⟩ :: outer)
    (role : RoleRel frame.role label) {info : Header} (hdr : HeaderRel info n) :
    declaration x frame info.tag s ⦃ r => r = PrivateScope.declaration ⟨n, label⟩ outer ⦄ := by
  simp only [declaration, PrivateScope.declaration, site.role_eq role 4#usize "name" rfl, Std.bind_ok]
  cases label == "name" with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (member_spec info.tag)
    intro sort classified
    rw [classified, hdr.tag]
    cases Full.Privates.member n.kind with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (path.ancestor 1#usize)
      intro got found
      rw [eq] at found
      change (projection (specSource src) x).Parent got outer[0]? at found
      rw [← List.head?_eq_getElem?] at found
      generalize outer.head? = a at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some present key => exact body_spec all present key

private theorem super_base_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    super_base x h ⦃ r => r = (n.atRole "expression").any (·.kind == .superKeyword) ⦄ := by
  rw [super_base]
  apply WP.spec_bind (roles.read_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = a at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info expr hdr =>
    simp only [Option.any_some, ← hdr.tag]
    cases info.tag <;> exact (WP.spec_ok _).mpr rfl

private theorem reference_site (a : Full.Ancestor) :
    PrivateScope.reference a = match Full.PrivateCheck.site a.parent.kind with
      | .access => a.role == "name" && !(a.parent.atRole "expression").any (·.kind == .superKeyword)
      | .operator => Full.PrivateCheck.membership a.parent (a.role == "left")
      | .loop | .other => false := by
  rw [PrivateScope.reference]
  generalize a.parent.kind = k
  cases k <;> rfl

private theorem reference_spec (all : Complete (specSource src) x)
    (parent : At (specSource src) x frame.parent n) (role : RoleRel frame.role label)
    {info : Header} (hdr : HeaderRel info n) :
    reference x frame info.tag ⦃ r => r = PrivateScope.reference ⟨n, label⟩ ⦄ := by
  rw [reference, reference_site]
  apply WP.spec_bind (private_check.site_of_spec info.tag)
  intro code found
  rw [hdr.tag] at found
  simp only [← found, site.role_eq role 4#usize "name" rfl, site.role_eq role 72#usize "left" rfl,
    Std.bind_ok]
  cases code with
  | Access =>
    cases label == "name" with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (super_base_spec all parent)
      rintro _ rfl
      exact (WP.spec_ok _).mpr rfl
  | Operator => exact private_check.membership_spec all parent (label == "left")
  | Loop | Other => exact (WP.spec_ok _).mpr rfl

private theorem valid_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (span : text.Span) :
    valid src x s span ⦃ r => r =
      PrivateScope.valid (specSource src) (specSpan span) (Full.CheckCursor.path fs) ⦄ := by
  rw [valid]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got seen
  change (projection (specSource src) x).Parent got (Full.CheckCursor.path fs)[0]? at seen
  generalize eq : Full.CheckCursor.path fs = trail at seen ⊢
  cases trail with
  | nil =>
    cases seen
    exact (WP.spec_ok _).mpr rfl
  | cons a outer =>
    rw [List.getElem?_cons_zero] at seen
    cases seen with
    | @some frame owner fieldName present role =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      rw [PrivateScope.valid]
      apply WP.spec_bind (declaration_spec all path eq role hdr)
      rintro _ rfl
      cases PrivateScope.declaration ⟨owner, fieldName⟩ outer with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        apply WP.spec_bind (reference_spec all present role hdr)
        rintro _ rfl
        cases PrivateScope.reference ⟨owner, fieldName⟩ with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (check_keys.read_spec src span .Private)
          intro key read
          change check_keys.Valid src key
            (Full.SourceKey.value (specSource src) (specSpan span) .privateName) at read
          generalize Full.SourceKey.value (specSource src) (specSpan span) .privateName = v at read ⊢
          cases read with
          | none => exact (WP.spec_ok _).mpr rfl
          | some reads =>
            have done := declared_loop_spec all path reads 0#usize
            rw [eq] at done
            exact done

theorem violation_spec (all : Complete (specSource src) x)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    violation src x info s ⦃ r => r.map specSpan =
      PrivateScope.violation (specSource src) ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  simp only [violation, private_eq, hdr.tag, Std.bind_ok, PrivateScope.violation, ← hdr.span]
  cases n.kind == .privateIdentifier with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (valid_spec all path info.span)
    rintro _ rfl
    cases PrivateScope.valid (specSource src) (specSpan info.span) (Full.CheckCursor.path fs) <;>
      exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.class_private.scope
