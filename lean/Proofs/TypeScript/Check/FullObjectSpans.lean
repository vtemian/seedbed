import Proofs.TypeScript.Check.FullChoiceObjectCheckBody
import Proofs.TypeScript.Check.FullSite
import Spec.TypeScript.Full.CheckObjectRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.object_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem shorthand_eq (t : Tag) :
    shorthand t = ok (t.view == .shorthandPropertyAssignment) := by
  cases t <;> rfl

private def titled (k : Full.Kind) : Bool :=
  k.dataProperty || k.accessorMember ||
    [Full.Kind.methodDeclaration, .methodSignature, .propertyDeclaration,
      .propertySignature].contains k

private theorem named_eq (t : Tag) : named t = ok (titled t.view) := by
  cases t <;> rfl

private theorem comma_eq (t : Tag) : comma t = ok (t.view == .commaToken) := by
  cases t <;> rfl

theorem marker_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {key : Usize} {role : String} (known : Full.CheckView.roleKey key.val = some role)
    (env : Full.CheckEnv) (outer : List Full.Ancestor) :
    marker x h key ⦃ r => r.map specSpan = Full.badMarker role env ⟨n, outer⟩ ⦄ := by
  rw [marker, Full.badMarker]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [data_eq, hdr.tag, Std.bind_ok]
  cases n.kind.dataProperty with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.read_spec all node known)
    intro got found
    generalize n.atRole role = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some label => exact (WP.spec_ok _).mpr (congrArg some label.span)

private def covers (n : Full.Node) (P : List Full.Ancestor) : Option Span :=
  if n.kind == .shorthandPropertyAssignment then
    (n.atRole "equalsToken").bind fun mark => P.head?.bind fun a =>
      if a.parent.kind == .objectLiteralExpression then
        if Full.assignmentPath (P.drop 1) then none else some mark.span
      else none
  else none

private theorem covers_eq (env : Full.CheckEnv) (P : List Full.Ancestor) :
    Full.coverDefault env ⟨n, P⟩ = covers n P := by
  rw [Full.coverDefault, covers]
  dsimp only
  cases n.kind == .shorthandPropertyAssignment with
  | false => rfl
  | true =>
    cases P with
    | nil => cases n.atRole "equalsToken" <;> rfl
    | cons a outer =>
      change _ = (n.atRole "equalsToken").bind fun mark =>
        if a.parent.kind == .objectLiteralExpression then
          if Full.assignmentPath outer then none else some mark.span
        else none
      dsimp only
      cases a.parent.kind == .objectLiteralExpression <;>
        cases Full.assignmentPath outer <;> cases n.atRole "equalsToken" <;> rfl

theorem cover_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv) :
    cover x h s ⦃ r => r.map specSpan =
      Full.coverDefault env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [cover, covers_eq, covers]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [shorthand_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .shorthandPropertyAssignment with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 25#usize) (role := "equalsToken") all node rfl)
    intro got found
    generalize n.atRole "equalsToken" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some mark =>
      apply WP.spec_bind (signatures.owner_spec path)
      intro got above
      have run := write.path.assigned_from all path 1#usize
      generalize Full.CheckCursor.path fs = P at above run ⊢
      cases P with
      | nil =>
        cases above
        exact (WP.spec_ok _).mpr rfl
      | cons a outer =>
        change ChildView _ _ got (some a.parent) at above
        cases above with
        | some present =>
          apply WP.spec_bind (all.header present)
          rintro _ ⟨top, rfl, label⟩
          simp only [object_eq, label.tag, Std.bind_ok, Option.bind_some, List.head?_cons]
          cases a.parent.kind == .objectLiteralExpression with
          | false => exact (WP.spec_ok _).mpr rfl
          | true =>
            apply WP.spec_bind run
            rintro got eq
            change got = Full.assignmentPath outer at eq
            rw [eq]
            change _ ⦃ r => Option.map specSpan r =
              if Full.assignmentPath outer then none else some _ ⦄
            cases Full.assignmentPath outer with
            | true => exact (WP.spec_ok _).mpr rfl
            | false => exact (WP.spec_ok _).mpr (congrArg some mark.span)

private def owns (P : List Full.Ancestor) : Option Full.Kind :=
  P[0]?.bind fun a =>
    if a.role == "name" then
      P[1]?.bind fun b => if b.parent.kind == .objectLiteralExpression then some a.parent.kind else none
    else none

private theorem bad_key_eq (kind : Full.Kind) (env : Full.CheckEnv) (P : List Full.Ancestor) :
    Full.badKey kind env ⟨n, P⟩ =
      if n.kind == kind then
        (owns P).bind fun owner =>
          if kind == .privateIdentifier || owner.dataProperty then some n.span else none
      else none := by
  rw [Full.badKey]
  dsimp only
  cases n.kind == kind with
  | false => rfl
  | true =>
    match P with
    | [] => rfl
    | [a] =>
      change none = Option.bind (if a.role == "name" then none else none) _
      cases a.role == "name" <;> rfl
    | a :: b :: rest =>
      change _ = Option.bind (if a.role == "name" then
        if b.parent.kind == .objectLiteralExpression then some a.parent.kind else none
        else none) _
      dsimp only
      cases a.role == "name" <;> cases b.parent.kind == .objectLiteralExpression <;>
        first
        | rfl
        | (change _ = if kind == .privateIdentifier || a.parent.kind.dataProperty then _ else _
           cases kind == .privateIdentifier || a.parent.kind.dataProperty <;> rfl)

private theorem key_owner_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) :
    key_owner x s ⦃ r => r.map Tag.view = owns (Full.CheckCursor.path fs) ⦄ := by
  rw [key_owner, owns]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got rel
  have second := signatures.parent_spec path 1#usize
  rw [List.head?_drop] at second
  change (projection (specSource src) x).Parent got (Full.CheckCursor.path fs)[0]? at rel
  change _ ⦃ r => ChildView (specSource src) x r ((Full.CheckCursor.path fs)[1]?.map _) ⦄ at second
  generalize (Full.CheckCursor.path fs)[0]? = low at rel ⊢
  generalize (Full.CheckCursor.path fs)[1]? = high at second ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some frame m role_ present code =>
    dsimp only [Option.bind_some]
    rw [site.role_eq code 4#usize "name" rfl]
    apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
    rintro _ rfl
    cases role_ == "name" with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind second
      intro got above
      cases high with
      | none =>
        cases above
        exact (WP.spec_ok _).mpr rfl
      | some b =>
        change ChildView _ _ got (some b.parent) at above
        cases above with
        | some there =>
          apply WP.spec_bind (all.header there)
          rintro _ ⟨top, rfl, label⟩
          simp only [object_eq, label.tag, Std.bind_ok, Option.bind_some]
          cases b.parent.kind == .objectLiteralExpression with
          | false => exact (WP.spec_ok _).mpr rfl
          | true =>
            apply WP.spec_bind (all.header present)
            rintro _ ⟨info, rfl, hdr⟩
            exact (WP.spec_ok _).mpr (congrArg some hdr.tag)

theorem private_name_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv) :
    private_name x h s ⦃ r => r.map specSpan =
      Full.badKey .privateIdentifier env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [private_name, bad_key_eq]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  rw [← hdr.span]
  have own := key_owner_spec all path
  dsimp only
  apply WP.spec_bind (Pₘ := fun b => b = (n.kind == .privateIdentifier)) (by
    rw [← hdr.tag]
    cases info.tag <;> exact (WP.spec_ok _).mpr rfl)
  rintro _ rfl
  cases n.kind == .privateIdentifier with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind own
    intro got eq
    rw [← eq]
    cases got <;> exact (WP.spec_ok _).mpr rfl

theorem bigint_name_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv) :
    bigint_name x h s ⦃ r => r.map specSpan =
      Full.badKey .bigIntLiteral env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [bigint_name, bad_key_eq]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  rw [← hdr.span]
  have own := key_owner_spec all path
  dsimp only
  apply WP.spec_bind (Pₘ := fun b => b = (n.kind == .bigIntLiteral)) (by
    rw [← hdr.tag]
    cases info.tag <;> exact (WP.spec_ok _).mpr rfl)
  rintro _ rfl
  cases n.kind == .bigIntLiteral with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind own
    intro got eq
    rw [← eq]
    cases got with
    | none => exact (WP.spec_ok _).mpr rfl
    | some owner =>
      dsimp only
      rw [data_eq]
      apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
      rintro _ rfl
      change _ ⦃ r => Option.map specSpan r = if owner.view.dataProperty then _ else _ ⦄
      cases owner.view.dataProperty <;> exact (WP.spec_ok _).mpr rfl

theorem computed_comma_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv) :
    computed_comma x h s ⦃ r => r.map specSpan =
      Full.computedComma env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  have shape : Full.computedComma env ⟨n, Full.CheckCursor.path fs⟩ = (do
      guard (n.kind == .computedPropertyName)
      let a ← (Full.CheckCursor.path fs).head?
      guard (titled a.parent.kind)
      let expr ← n.atRole "expression"
      guard ((expr.atRole "operatorToken").any (·.kind == .commaToken))
      return expr.span) := rfl
  rw [computed_comma, shape]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  have above := signatures.owner_spec path
  dsimp only
  apply WP.spec_bind (Pₘ := fun b => b = (n.kind == .computedPropertyName)) (by
    rw [← hdr.tag]
    cases info.tag <;> exact (WP.spec_ok _).mpr rfl)
  rintro _ rfl
  cases n.kind == .computedPropertyName with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind above
    intro got up
    generalize (Full.CheckCursor.path fs).head? = top at up ⊢
    cases top with
    | none =>
      cases up
      exact (WP.spec_ok _).mpr rfl
    | some a =>
      change ChildView _ _ got (some a.parent) at up
      cases up with
      | some there =>
        apply WP.spec_bind (all.header there)
        rintro _ ⟨outer, rfl, label⟩
        simp only [named_eq, label.tag, Std.bind_ok]
        change _ ⦃ r => Option.map specSpan r = (do
          guard (titled a.parent.kind)
          let expr ← n.atRole "expression"
          guard ((expr.atRole "operatorToken").any (·.kind == .commaToken))
          return expr.span) ⦄
        cases titled a.parent.kind with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
          intro got found
          generalize n.atRole "expression" = value at found ⊢
          cases found with
          | none => exact (WP.spec_ok _).mpr rfl
          | @some key expr present =>
            apply WP.spec_bind (roles.read_spec (key := 101#usize) (role := "operatorToken") all
              present rfl)
            intro got seen
            change _ ⦃ r => Option.map specSpan r = (do
              guard ((expr.atRole "operatorToken").any (·.kind == .commaToken))
              return expr.span) ⦄
            generalize expr.atRole "operatorToken" = operator at seen ⊢
            cases seen with
            | none => exact (WP.spec_ok _).mpr rfl
            | @some mark op hop =>
              simp only [comma_eq, hop.tag, Std.bind_ok, Option.any_some]
              rcases Bool.eq_false_or_eq_true (op.kind == .commaToken) with yes | yes
              · simp only [yes, ↓reduceIte]
                apply WP.spec_bind (all.header present)
                rintro _ ⟨inner, rfl, last⟩
                exact (WP.spec_ok _).mpr (congrArg some last.span)
              · simp only [yes, Bool.false_eq_true, ↓reduceIte]
                exact (WP.spec_ok _).mpr rfl

structure Hits.Rel (r : Hits) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  cover : r.cover.map specSpan = Full.coverDefault env v
  problem : Reports Full.ChoiceObjectCheck.group r.problem
    (Full.ChoiceObjectCheck.group.classifier env v)
  optional : r.optional.map specSpan = Full.badMarker "questionToken" env v
  definite : r.definite.map specSpan = Full.badMarker "exclamationToken" env v
  secret : r.private_name.map specSpan = Full.badKey .privateIdentifier env v
  bigint : r.bigint_name.map specSpan = Full.badKey .bigIntLiteral env v
  computed : r.computed_comma.map specSpan = Full.computedComma env v

theorem check_objects_ready (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_objects src x h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_objects]
  apply WP.spec_bind (cover_spec all node path env)
  intro a ha
  apply WP.spec_bind (check_object_check_ready all node path env bytes)
  intro b hb
  apply WP.spec_bind (marker_spec (key := 5#usize) all node rfl env _)
  intro c hc
  apply WP.spec_bind (marker_spec (key := 24#usize) all node rfl env _)
  intro d hd
  apply WP.spec_bind (private_name_spec all node path env)
  intro e he
  apply WP.spec_bind (bigint_name_spec all node path env)
  intro f hf
  apply WP.spec_bind (computed_comma_spec all node path env)
  intro g hg
  exact (WP.spec_ok _).mpr ⟨ha, hb, hc, hd, he, hf, hg⟩

end seedbed_typescript.check.object_check
