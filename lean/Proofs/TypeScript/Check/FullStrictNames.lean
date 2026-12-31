import Proofs.TypeScript.Check.FullContainer
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Check.FullStrictMode
import Proofs.TypeScript.Check.FullWriteReads
import Spec.TypeScript.Full.CheckStrictRun
import Spec.TypeScript.Full.CheckWriteRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.strict_names

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Hits.view (hits : Hits) : Full.StrictCheck.Result :=
  ⟨hits.reserved.map specSpan, hits.contextual.map specSpan, hits.restricted.map specSpan,
    hits.with_statement.map specSpan, hits.delete_identifier.map specSpan,
    hits.labelled_declaration.map specSpan⟩

private def Site.of : Full.Kind → Site
  | .identifier => .Name
  | .withStatement => .With
  | .deleteExpression => .Delete
  | .labeledStatement => .Label
  | _ => .Other

private theorem site_eq (t : Tag) : site t = ok (.of t.view) := by
  cases t <;> simp only [site, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def Owner.of : Full.Kind → Owner
  | .propertyDeclaration | .propertySignature | .methodDeclaration | .methodSignature
  | .getAccessor | .setAccessor | .enumMember | .propertyAssignment
  | .propertyAccessExpression => .Named
  | .qualifiedName => .Right
  | .bindingElement | .importSpecifier => .Renamed
  | .exportSpecifier | .jsxAttribute | .jsxSelfClosingElement | .jsxOpeningElement
  | .jsxClosingElement => .Always
  | _ => .Never

private theorem owner_eq (t : Tag) : owner t = ok (.of t.view) := by
  cases t <;> simp only [owner, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem name_eq (a : Full.Ancestor) : a.identifierName = match Owner.of a.parent.kind with
    | .Named => a.role == "name"
    | .Right => a.role == "right"
    | .Renamed => a.role == "propertyName"
    | .Always => true
    | .Never => false := by
  rw [Full.Ancestor.identifierName]
  cases a.parent.kind <;> rfl

private theorem declares_eq (t : Tag) :
    declares t = ok (t.view == .variableDeclaration || t.view == .bindingElement) := by
  cases t <;> rfl

private theorem functional_eq (t : Tag) : functional t =
    ok (t.view == .parameter || (t.view == .functionDeclaration || t.view == .functionExpression)) := by
  cases t <;> rfl

private theorem declaration_eq (t : Tag) :
    declaration t = ok (Full.StrictCheck.declaration t.view) := by
  cases t <;> rfl

private theorem simple_eq (t : Tag) : simple t = ok (t.view == .identifier) := by
  cases t <;> rfl

private theorem words (word : Slice U8) (text : String) (same : specSource word = Initial.ascii text)
    {src : Slice U8} {key : check_keys.Key} {xs : List Nat} (reads : key.Reads src xs) :
    check_keys.word src key word ⦃ r => r = (xs == Initial.ascii text) ⦄ := by
  rw [← same]
  exact check_keys.word_spec reads word

private theorem either {m : Result Bool} {a b : Bool} (first : m ⦃ r => r = a ⦄)
    {next : Result Bool} (second : next ⦃ r => r = b ⦄) :
    (do
      let hit ← m
      if hit then ok true else next) ⦃ r => r = (a || b) ⦄ := by
  apply WP.spec_bind first
  intro r eq
  subst r
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false => exact second

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame} {key : check_keys.Key} {xs : List Nat}

private theorem future_spec (reads : key.Reads src xs) :
    future src key ⦃ r => r = Full.StrictCheck.future xs ⦄ := by
  have shape : Full.StrictCheck.future xs = (xs == Initial.ascii "implements" ||
      (xs == Initial.ascii "interface" || (xs == Initial.ascii "let" ||
      (xs == Initial.ascii "package" || (xs == Initial.ascii "private" ||
      (xs == Initial.ascii "protected" || (xs == Initial.ascii "public" ||
      (xs == Initial.ascii "static" || (xs == Initial.ascii "yield" || false))))))))) := rfl
  rw [shape, Bool.or_false]
  simp only [future, lift, Std.bind_ok]
  exact either (words _ _ rfl reads) (either (words _ _ rfl reads) (either (words _ _ rfl reads)
    (either (words _ _ rfl reads) (either (words _ _ rfl reads) (either (words _ _ rfl reads)
      (either (words _ _ rfl reads) (either (words _ _ rfl reads) (words _ _ rfl reads))))))))

private theorem limited_spec (reads : key.Reads src xs) :
    restricted_word src key ⦃ r => r = Full.StrictCheck.limited xs ⦄ := by
  rw [Full.StrictCheck.limited]
  simp only [restricted_word, lift, Std.bind_ok]
  exact either (words _ _ rfl reads) (words _ _ rfl reads)

private theorem outside_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) :
    outside x s ⦃ r => r = Full.StrictCheck.outside (Full.CheckCursor.path fs) ⦄ := by
  rw [outside, Full.StrictCheck.outside]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got hv
  rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?] at hv
  generalize (Full.CheckCursor.path fs).head? = ancestor at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some frame parent role present held =>
    have inner : excluded x frame ⦃ r =>
        r = Full.Ancestor.identifierName ⟨parent, role⟩ ⦄ := by
      rw [excluded, name_eq]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      dsimp only
      rw [owner_eq, hdr.tag, Std.bind_ok]
      cases Owner.of parent.kind with
      | Named =>
        dsimp only
        rw [site.role_eq held 4#usize "name" rfl]
        exact (WP.spec_ok _).mpr rfl
      | Right =>
        dsimp only
        rw [site.role_eq held 73#usize "right" rfl]
        exact (WP.spec_ok _).mpr rfl
      | Renamed =>
        dsimp only
        rw [site.role_eq held 46#usize "propertyName" rfl]
        exact (WP.spec_ok _).mpr rfl
      | Always => exact (WP.spec_ok _).mpr rfl
      | Never => exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind inner
    rintro _ rfl
    rw [Option.any_some]
    cases Full.Ancestor.identifierName ⟨parent, role⟩ <;> exact (WP.spec_ok _).mpr rfl

private theorem is_strict_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) :
    is_strict ⟨src, x, h, s, env.externalModule⟩ ⦃ r =>
      r = (Full.Visit.mk n (Full.CheckCursor.path fs)).strict env ⦄ := by
  exact strict.strict_spec all node path env bytes

private theorem awaits_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (h : Handle) {info : Header}
    (hdr : HeaderRel info n) (reads : key.Reads src xs) :
    awaits ⟨src, x, h, s, env.externalModule⟩ info key ⦃ r => r =
      Full.StrictCheck.awaits env ⟨n, Full.CheckCursor.path fs⟩ xs ⦄ := by
  have flag : info.flags.await_context = n.flags.awaitContext :=
    congrArg Full.Flags.awaitContext hdr.flags
  simp only [awaits, lift, Std.bind_ok, flag, Full.StrictCheck.awaits]
  apply WP.spec_bind (words _ "await" rfl reads)
  rintro _ rfl
  cases xs == Initial.ascii "await" with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.flags.awaitContext with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      cases env.externalModule with
      | false => exact (WP.spec_ok _).mpr rfl
      | true => exact container.top_level_spec all path n

private theorem yields_spec {info : Header} (hdr : HeaderRel info n) (reads : key.Reads src xs) :
    yields src info key ⦃ r => r = Full.StrictCheck.yields n xs ⦄ := by
  have flag : info.flags.yield_context = n.flags.yieldContext :=
    congrArg Full.Flags.yieldContext hdr.flags
  simp only [yields, lift, Std.bind_ok, flag, Full.StrictCheck.yields]
  cases n.flags.yieldContext with
  | false => exact (WP.spec_ok _).mpr rfl
  | true => exact words _ "yield" rfl reads

private theorem contextual_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src)
    {info : Header} (hdr : HeaderRel info n) (reads : key.Reads src xs) :
    contextual ⟨src, x, h, s, env.externalModule⟩ info key ⦃ r => r.view =
      Full.StrictCheck.context env ⟨n, Full.CheckCursor.path fs⟩ xs ⦄ := by
  have later : (do
      let b1 ← awaits ⟨src, x, h, s, env.externalModule⟩ info key
      if b1 then do
        let hits ← empty
        ok {hits with contextual := some info.span}
      else do
        let b2 ← yields src info key
        if b2 then do
          let hits ← empty
          ok {hits with contextual := some info.span}
        else empty) ⦃ r => r.view =
      if Full.StrictCheck.awaits env ⟨n, Full.CheckCursor.path fs⟩ xs ||
          Full.StrictCheck.yields n xs then
        {Full.StrictCheck.empty with contextual := some n.span}
      else Full.StrictCheck.empty ⦄ := by
    rw [← hdr.span]
    simp only [empty, Std.bind_ok]
    apply WP.spec_bind (awaits_spec all path env h hdr reads)
    rintro _ rfl
    cases Full.StrictCheck.awaits env ⟨n, Full.CheckCursor.path fs⟩ xs with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      apply WP.spec_bind (yields_spec hdr reads)
      rintro _ rfl
      cases Full.StrictCheck.yields n xs <;> exact (WP.spec_ok _).mpr rfl
  rw [contextual, Full.StrictCheck.context]
  dsimp only
  apply WP.spec_bind (future_spec reads)
  rintro _ rfl
  cases Full.StrictCheck.future xs with
  | false => exact later
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    apply WP.spec_bind (is_strict_spec all node path env bytes)
    rintro _ rfl
    cases (Full.Visit.mk n (Full.CheckCursor.path fs)).strict env with
    | false => exact later
    | true =>
      rw [← hdr.span]
      simp only [empty, ↓reduceIte, Std.bind_ok]
      exact (WP.spec_ok _).mpr rfl

private theorem binding_eq {info : Header} (hdr : HeaderRel info n) :
    binding info = ok (Full.StrictCheck.binding n) := by
  have flag : info.flags.ambient = n.flags.ambient := congrArg Full.Flags.ambient hdr.flags
  simp only [binding, declares_eq, functional_eq, hdr.tag, Std.bind_ok, flag,
    Full.StrictCheck.binding]
  cases n.kind == .variableDeclaration || n.kind == .bindingElement <;>
    cases n.kind == .parameter || (n.kind == .functionDeclaration ||
      n.kind == .functionExpression) <;>
    cases n.flags.ambient <;> rfl

private theorem assigns_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {t : Tag} (tag : t.view = n.kind) :
    write.assigns x h t ⦃ r => r = n.isAssignment ⦄ := by
  rw [write.assigns, write.binary_eq, tag, Std.bind_ok, Full.WriteCheck.assignment]
  cases n.kind == .binaryExpression with
  | false => exact (WP.spec_ok _).mpr rfl
  | true => exact write.symbol_spec all node .Any

private theorem bound_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) :
    bound x s ⦃ r => r = Full.StrictCheck.bound (Full.CheckCursor.path fs) ⦄ := by
  rw [bound, Full.StrictCheck.bound]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got hv
  rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?] at hv
  generalize (Full.CheckCursor.path fs).head? = ancestor at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some frame parent role present held =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    dsimp only
    rw [site.role_eq held 4#usize "name" rfl, site.role_eq held 107#usize "operand" rfl,
      site.role_eq held 72#usize "left" rfl]
    simp only [Std.bind_ok, binding_eq hdr]
    cases role == "name" with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      cases role == "operand" with
      | true => exact write.writes_spec all present hdr.tag
      | false =>
        cases role == "left" with
        | true => exact assigns_spec all present hdr.tag
        | false => exact (WP.spec_ok _).mpr rfl

private theorem identifier_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src)
    {info : Header} (hdr : HeaderRel info n) :
    identifier ⟨src, x, h, s, env.externalModule⟩ info ⦃ r => r.view =
      Full.StrictCheck.identifier env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  have flag : info.flags.ambient = n.flags.ambient := congrArg Full.Flags.ambient hdr.flags
  rw [identifier, Full.StrictCheck.identifier]
  dsimp only
  rw [bytes]
  apply WP.spec_bind (check_keys.read_spec src info.span .Scalar)
  intro got valid
  rw [hdr.span] at valid
  change check_keys.Valid src got (replayName (specSource src) n.span.start n.span.stop) at valid
  generalize replayName (specSource src) n.span.start n.span.stop = spelled at valid ⊢
  cases valid with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key xs reads =>
    dsimp only
    apply WP.spec_bind (limited_spec reads)
    rintro _ rfl
    cases Full.StrictCheck.limited xs with
    | true =>
      simp only [↓reduceIte, restricted]
      apply WP.spec_bind (bound_spec all path)
      rintro _ rfl
      cases Full.StrictCheck.bound (Full.CheckCursor.path fs) with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        apply WP.spec_bind (is_strict_spec all node path env bytes)
        rintro _ rfl
        cases (Full.Visit.mk n (Full.CheckCursor.path fs)).strict env with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          rw [← hdr.span]
          simp only [empty, ↓reduceIte, Std.bind_ok]
          exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, flag]
      cases n.flags.ambient with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        apply WP.spec_bind (outside_spec all path)
        rintro _ rfl
        cases Full.StrictCheck.outside (Full.CheckCursor.path fs) with
        | false => exact (WP.spec_ok _).mpr rfl
        | true => exact contextual_spec all node path env bytes hdr reads

private theorem labelled_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    labelled x h ⦃ r => r.view = Full.StrictCheck.label n ⦄ := by
  rw [labelled, Full.StrictCheck.label]
  apply WP.spec_bind (roles.read_spec (key := 28#usize) (role := "statement") all node rfl)
  intro got found
  generalize n.atRole "statement" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info stmt hdr =>
    dsimp only
    rw [declaration_eq, hdr.tag, Std.bind_ok]
    cases Full.StrictCheck.declaration stmt.kind with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (roles.read_spec (key := 34#usize) (role := "label") all node rfl)
      intro got found
      generalize n.atRole "label" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some mark =>
        dsimp only
        rw [← mark.span]
        simp only [empty, Std.bind_ok]
        exact (WP.spec_ok _).mpr rfl

private theorem deleted_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    deleted x h ⦃ r => r.view = Full.StrictCheck.operand n ⦄ := by
  rw [deleted, Full.StrictCheck.operand]
  apply WP.spec_bind (roles.read_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info value hdr =>
    dsimp only
    rw [simple_eq, hdr.tag, Std.bind_ok]
    cases value.kind == .identifier with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      rw [← hdr.span]
      simp only [empty, ↓reduceIte, Std.bind_ok]
      exact (WP.spec_ok _).mpr rfl

private theorem gated {m : Result Bool} {on : Bool} (strict : m ⦃ r => r = on ⦄)
    {body : Result Hits} {want : Full.StrictCheck.Result} (inner : body ⦃ r => r.view = want ⦄) :
    (do
      let b ← m
      if b then body else empty) ⦃ r => r.view =
        if on then want else Full.StrictCheck.empty ⦄ := by
  apply WP.spec_bind strict
  intro r eq
  subst r
  cases on with
  | true => exact inner
  | false => exact (WP.spec_ok _).mpr rfl

theorem check_strict_names_in_spec (all : Complete (specSource src) x)
    (seen : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_strict_names_in src x h info (s, env.externalModule) ⦃ r =>
      r.view = Full.StrictCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  change located ⟨src, x, h, s, env.externalModule⟩ info ⦃ r =>
    r.view = Full.StrictCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄
  rw [Full.StrictCheck.result_eq, Full.StrictCheck.evaluate]
  have mode := is_strict_spec all seen path env bytes
  dsimp only
  rw [located, site_eq, hdr.tag, Std.bind_ok]
  by_cases a : n.kind = .identifier
  · rw [a]
    exact identifier_spec all seen path env bytes hdr
  · by_cases b : n.kind = .withStatement
    · rw [b]
      apply gated mode
      rw [← hdr.span]
      change (do
        let o ← operand.token_at src x info.span.start
        let hits ← empty
        ok {hits with with_statement := o}) ⦃ _ ⦄
      apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
      intro got eq
      simp only [empty, Std.bind_ok]
      change WP.spec (ok _) (fun r : Hits => r.view = {Full.StrictCheck.empty with
        withStatement := Full.OperandCheck.tokenAt env info.span.start.val})
      rw [← eq]
      exact (WP.spec_ok _).mpr rfl
    · by_cases c : n.kind = .deleteExpression
      · rw [c]
        exact gated mode (deleted_spec all seen)
      · by_cases d : n.kind = .labeledStatement
        · rw [d]
          exact gated mode (labelled_spec all seen)
        · have other : Site.of n.kind = .Other := by
            generalize n.kind = k at a b c d
            cases k <;> first | contradiction | rfl
          rw [other, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
            beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr d]
          exact (WP.spec_ok _).mpr rfl

theorem check_strict_names_using (all : Complete (specSource src) x)
    (seen : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (external : x.external.isSome = env.externalModule) :
    check_strict_names src x h info s ⦃ r =>
      r.view = Full.StrictCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  have same : core.option.Option.is_some x.external = env.externalModule := by
    rw [← external]
    cases x.external <;> rfl
  rw [check_strict_names, SourceFile.indicator, Std.bind_ok]
  dsimp only
  rw [same]
  exact check_strict_names_in_spec all seen hdr path env bytes kind

end seedbed_typescript.check.strict_names
