import Proofs.TypeScript.Check.FullChoiceAmbientModuleCheckMarks
import Proofs.TypeScript.Check.FullContainerOffset
import Proofs.TypeScript.Check.FullLoopAwait
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Check.FullRelativeName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.ambient_module_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceAmbientModuleCheck.group

private theorem source_file_eq (t : Tag) : source_file t = ok (t.view == .sourceFile) := by
  cases t <;> rfl

private theorem module_block_eq (t : Tag) : module_block t = ok (t.view == .moduleBlock) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem import_eq (t : Tag) : «import» t = ok (t.view == .importDeclaration) := by
  cases t <;> rfl

private theorem exporting_eq (t : Tag) :
    exporting t = ok (t.view == .exportDeclaration || t.view == .exportAssignment) := by
  cases t <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem surrounds_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) :
    surrounds x s i ⦃ r => r = (((Full.CheckCursor.path fs).drop i.val).head?).any
      (·.parent.ambientModule) ⦄ := by
  rw [surrounds]
  apply WP.spec_bind (signatures.parent_spec path i)
  intro got found
  generalize ((Full.CheckCursor.path fs).drop i.val).head? = value at found ⊢
  cases value with
  | none =>
    cases found
    exact (WP.spec_ok _).mpr rfl
  | some a =>
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      exact modifier_check.ambient_module_spec all present hdr

private theorem rooted_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) :
    rooted x s i ⦃ r => r = (((Full.CheckCursor.path fs).drop i.val).head?).any
      (·.parent.kind == .sourceFile) ⦄ := by
  rw [rooted]
  apply WP.spec_bind (container.owner_spec all path i)
  intro got eq
  generalize ((Full.CheckCursor.path fs).drop i.val).head? = value at eq ⊢
  cases got with
  | none => cases value <;> first | contradiction | exact (WP.spec_ok _).mpr rfl
  | some tag =>
    cases value with
    | none => contradiction
    | some a =>
      have same : tag.view = a.parent.kind := Option.some.inj eq
      dsimp only
      rw [source_file_eq, same]
      exact (WP.spec_ok _).mpr rfl

private theorem blocked_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) :
    blocked x s i ⦃ r => r = (((Full.CheckCursor.path fs).drop i.val).head?).any
      (·.parent.kind == .moduleBlock) ⦄ := by
  rw [blocked]
  apply WP.spec_bind (container.owner_spec all path i)
  intro got eq
  generalize ((Full.CheckCursor.path fs).drop i.val).head? = value at eq ⊢
  cases got with
  | none => cases value <;> first | contradiction | exact (WP.spec_ok _).mpr rfl
  | some tag =>
    cases value with
    | none => contradiction
    | some a =>
      have same : tag.view = a.parent.kind := Option.some.inj eq
      dsimp only
      rw [module_block_eq, same]
      exact (WP.spec_ok _).mpr rfl

private def around (env : Full.CheckEnv) (xs : List Full.Ancestor) : Bool :=
  if xs.length = 1 then env.externalModule && xs.head?.any (·.parent.kind == .sourceFile)
  else if xs.length = 3 then
    !env.externalModule && (xs.head?.any (·.parent.kind == .moduleBlock) &&
      ((xs.drop 1).head?.any (·.parent.ambientModule) &&
        (xs.drop 2).head?.any (·.parent.kind == .sourceFile)))
  else false

private theorem around_eq (env : Full.CheckEnv) (xs : List Full.Ancestor) :
    around env xs = Full.augmentation env xs := by
  match xs with
  | [] => rfl
  | [a] =>
    change (env.externalModule && (a.parent.kind == .sourceFile)) =
      ((a.parent.kind == .sourceFile) && env.externalModule)
    exact Bool.and_comm _ _
  | [_, _] => rfl
  | [a, b, c] =>
    change (!env.externalModule && ((a.parent.kind == .moduleBlock) &&
      (b.parent.ambientModule && (c.parent.kind == .sourceFile)))) =
      ((a.parent.kind == .moduleBlock) && b.parent.ambientModule &&
        (c.parent.kind == .sourceFile) && !env.externalModule)
    cases env.externalModule <;> cases a.parent.kind == .moduleBlock <;>
      cases b.parent.ambientModule <;> cases c.parent.kind == .sourceFile <;> rfl
  | _ :: _ :: _ :: _ :: rest =>
    rw [around, ite_eq_right (by simp only [List.length_cons]; scalar_tac),
      ite_eq_right (by simp only [List.length_cons]; scalar_tac)]
    rfl

private theorem augments_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (external : x.external.isSome = env.externalModule) (i : Usize) (small : i.val ≤ 2) :
    augments x s i ⦃ r =>
      r = Full.augmentation env ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [augments, ← around_eq, around, List.length_drop]
  apply WP.spec_bind path.depth
  intro size bound
  step as ⟨j, hj⟩
  split
  next one =>
    rw [ite_eq_left (by scalar_tac), ← external, SourceFile.indicator, Std.bind_ok]
    cases x.external with
    | none => exact (WP.spec_ok _).mpr rfl
    | some _ => exact rooted_spec all path i
  next one =>
    rw [ite_eq_right (by scalar_tac)]
    step as ⟨k, hk⟩
    split
    next three =>
      rw [ite_eq_left (by scalar_tac), ← external, SourceFile.indicator, Std.bind_ok]
      cases x.external with
      | some _ => exact (WP.spec_ok _).mpr rfl
      | none =>
        apply WP.spec_bind (blocked_spec all path i)
        intro first eq
        rw [← eq]
        cases first with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (surrounds_spec all path j)
          intro second eq
          rw [List.drop_drop, ← hj, ← eq]
          cases second with
          | false => exact (WP.spec_ok _).mpr rfl
          | true =>
            simp only [↓reduceIte]
            step as ⟨m, hm⟩
            rw [List.drop_drop, ← hm]
            exact rooted_spec all path m
    next =>
      rw [ite_eq_right (by scalar_tac)]
      exact (WP.spec_ok _).mpr rfl

private theorem plain_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) {info : Header} {nm : Full.Node}
    (hdr : HeaderRel info nm) :
    (do
      let o ← check_keys.read src info.span .Quoted
      match o with
      | none => ok none
      | some value =>
        let b1 ← stars src value
        if b1 then
          let i ← marks.emit_pattern info.span
          ok (some i)
        else
          let o1 ← container.owner x s 0#usize
          match o1 with
          | none => ok none
          | some tag =>
            let b2 ← source_file tag
            if b2 then
              let b3 ← relative src value
              if b3 then
                let i ← marks.emit_relative info.span
                ok (some i)
              else ok none
            else
              let i ← marks.emit_nested info.span
              ok (some i)) ⦃ r =>
        Found r (Full.AmbientModules.plain env nm (Full.CheckCursor.path fs)) ⦄ := by
  rw [Full.AmbientModules.plain, bytes, ← hdr.span]
  apply WP.spec_bind (check_keys.read_spec src info.span .Quoted)
  intro got valid
  change check_keys.Valid src got
    (Full.AmbientModules.text (specSource src) (specSpan info.span)) at valid
  generalize Full.AmbientModules.text (specSource src) (specSpan info.span) = answer at valid ⊢
  cases valid with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k xs reads =>
    rw [Option.bind_some]
    apply WP.spec_bind (stars_spec reads)
    rintro _ rfl
    by_cases many : xs.count 42 > 1
    · rw [decide_eq_true many, ite_eq_left many]
      exact report_spec (marks.emit_pattern_spec _ _ rfl)
    · rw [decide_eq_false many, ite_eq_right many]
      apply WP.spec_bind (container.owner_spec all path 0#usize)
      intro got eq
      rw [show (0#usize).val = 0 from rfl, List.drop_zero] at eq
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr .none
      | some tag =>
        simp only [source_file_eq, Std.bind_ok, Option.map_some, Option.bind_some]
        cases tag.view == .sourceFile with
        | false => exact report_spec (marks.emit_nested_spec _ _ rfl)
        | true =>
          apply WP.spec_bind (relative_spec reads)
          rintro _ rfl
          cases Full.relativeName xs with
          | false => exact (WP.spec_ok _).mpr .none
          | true => exact report_spec (marks.emit_relative_spec _ _ rfl)

private theorem named_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (external : x.external.isSome = env.externalModule)
    {info title : Header} {nm : Full.Node} (hdr : HeaderRel info n)
    (label : HeaderRel title nm) :
    named src x s info title ⦃ r =>
      Found r (Full.AmbientModules.named env n nm (Full.CheckCursor.path fs)) ⦄ := by
  have global : info.flags.global = n.flags.globalAugmentation :=
    congrArg Full.Flags.globalAugmentation hdr.flags
  have around := augments_spec all path env external 0#usize (by scalar_tac)
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at around
  rw [named, Full.AmbientModules.named, global, signatures.ambient_eq hdr]
  cases n.flags.globalAugmentation with
  | true =>
    cases n.flags.ambient with
    | false => exact report_spec (marks.emit_global_spec _ _ label.span)
    | true =>
      apply WP.spec_bind around
      rintro _ rfl
      cases Full.augmentation env (Full.CheckCursor.path fs) with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_augmentation_spec _ _ label.span)
  | false =>
    cases n.flags.ambient with
    | false => exact report_spec (marks.emit_quoted_spec _ _ label.span)
    | true =>
      apply WP.spec_bind around
      rintro _ rfl
      cases Full.augmentation env (Full.CheckCursor.path fs) with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact plain_spec all path env bytes label

private theorem located {k : Alternative .ambient_module_check} {emit : text.Span → Result Issue}
    (emits : ∀ (at_ : text.Span) (m : Span), specSpan at_ = m →
      emit at_ ⦃ i => Found (some i) (some (k, m)) ⦄)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) {info : Header} (hdr : HeaderRel info n) :
    (do
      let o ← operand.token_at src x info.span.start
      match o with
      | none => ok none
      | some span =>
        let i ← emit span
        ok (some i)) ⦃ r =>
      Found r ((Full.AmbientModules.token env n).map fun at_ => (k, at_)) ⦄ := by
  rw [Full.AmbientModules.token, ← hdr.span]
  apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
  intro got eq
  change got.map specSpan = Full.OperandCheck.tokenAt env (specSpan info.span).start at eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr .none
  | some span => exact report_spec (emits span _ rfl)

private theorem module_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule)
    {info : Header} (hdr : HeaderRel info n) :
    module src x h s info ⦃ r =>
      Found r (Full.AmbientModules.module env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [module, Full.AmbientModules.module]
  apply WP.spec_bind (modifiers.collect_spec all node)
  intro seen eq
  have same : seen.export = n.hasModifier .exportKeyword :=
    (congrArg Full.Modifiers.Seen.exported eq).trans (modifiers.has_reverse _ _)
  rw [same]
  cases n.hasModifier .exportKeyword with
  | true => exact located marks.emit_exported_spec env bytes kind hdr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | some label => exact named_spec all path env bytes external hdr label

private theorem augmented_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    {info : Header} (hdr : HeaderRel info n) :
    augmented src x h info ⦃ r => Found r (Full.AmbientModules.augmented env n) ⦄ := by
  rw [augmented, Full.AmbientModules.augmented, exporting_eq, import_eq, hdr.tag, Std.bind_ok,
    Std.bind_ok]
  cases n.kind == .exportDeclaration || n.kind == .exportAssignment with
  | true => exact located marks.emit_augmentation_export_spec env bytes kind hdr
  | false =>
    cases n.kind == .importDeclaration with
    | true => exact located marks.emit_augmentation_import_spec env bytes kind hdr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      apply WP.spec_bind (external.specifier_spec all node hdr)
      intro got found
      generalize n.externalSpecifier = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | some _ => exact located marks.emit_augmentation_import_spec env bytes kind hdr

private theorem referenced_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) {info : Header} (hdr : HeaderRel info n) :
    referenced src x h info ⦃ r => Found r (Full.AmbientModules.referenced env n) ⦄ := by
  rw [referenced, Full.AmbientModules.referenced, bytes]
  apply WP.spec_bind (external.specifier_spec all node hdr)
  intro got found
  generalize n.externalSpecifier = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key spec present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨title, rfl, label⟩
    rw [Option.bind_some]
    simp only [text_eq, label.tag, Std.bind_ok]
    cases spec.kind == .stringLiteral with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      rw [← label.span]
      apply WP.spec_bind (check_keys.read_spec src title.span .Quoted)
      intro got valid
      change check_keys.Valid src got
        (Full.AmbientModules.text (specSource src) (specSpan title.span)) at valid
      generalize Full.AmbientModules.text (specSource src) (specSpan title.span) = answer
        at valid ⊢
      cases valid with
      | none => exact (WP.spec_ok _).mpr .none
      | @some k xs reads =>
        rw [Option.bind_some]
        apply WP.spec_bind (relative_spec reads)
        rintro _ rfl
        cases Full.relativeName xs with
        | false => exact (WP.spec_ok _).mpr .none
        | true => exact report_spec (marks.emit_relative_reference_spec _ _ hdr.span)

private theorem contained_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule)
    {info : Header} (hdr : HeaderRel info n) :
    contained src x h s info ⦃ r =>
      Found r (Full.AmbientModules.contained env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [contained, Full.AmbientModules.contained]
  apply WP.spec_bind (blocked_spec all path 0#usize)
  intro first eq
  have same : ((Full.CheckCursor.path fs).head?.map (·.parent.kind) == some .moduleBlock) =
      first := by
    rw [eq, show (0#usize).val = 0 from rfl, List.drop_zero]
    cases (Full.CheckCursor.path fs).head? <;> rfl
  rw [same]
  cases first with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (signatures.parent_spec path 1#usize)
    intro got found
    rw [List.head?_drop, show (1#usize).val = 1 from rfl] at found
    generalize (Full.CheckCursor.path fs)[1]?.map Full.Ancestor.parent = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some _ owner present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨above, rfl, over⟩
      rw [Option.bind_some]
      apply WP.spec_bind (modifier_check.ambient_module_spec all present over)
      rintro _ rfl
      cases owner.ambientModule with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        have around := augments_spec all path env external 2#usize (by scalar_tac)
        rw [show (2#usize).val = 2 from rfl] at around
        apply WP.spec_bind around
        rintro _ rfl
        have global : above.flags.global = owner.flags.globalAugmentation :=
          congrArg Full.Flags.globalAugmentation over.flags
        rw [global]
        cases Full.augmentation env ((Full.CheckCursor.path fs).drop 2) with
        | false => exact referenced_spec all node env bytes hdr
        | true =>
          cases owner.flags.globalAugmentation with
          | false => exact (WP.spec_ok _).mpr .none
          | true => exact augmented_spec all node env bytes kind hdr

theorem check_ambient_module_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) :
    check_ambient_module_check src x h info s ⦃ r => Found r
      (Full.ChoiceAmbientModuleCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.ambientModuleIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_ambient_module_check, Full.AmbientModules.steps_eq, Full.AmbientModules.steps]
  apply WP.spec_bind (modifier_check.ambient_module_spec all incoming hdr)
  rintro _ rfl
  cases n.ambientModule with
  | true => exact module_spec all incoming path env bytes kind external hdr
  | false => exact contained_spec all incoming path env bytes kind external hdr

theorem check_ambient_module_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_ambient_module_check src x h info s ⦃ r => Found r
      (Full.ChoiceAmbientModuleCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_ambient_module_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind) valid.external_eq

end seedbed_typescript.check.ambient_module_check
