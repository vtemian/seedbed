import Proofs.TypeScript.Parser.FullCheckAdapter
import Proofs.TypeScript.Parser.FullCheckComplete
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

open Spec.TypeScript
open parser.full

theorem check.check_enum_member_check_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n) :
    check.check_enum_member_check x h ⦃ r => r.map specSpan = n.privateEnumName ⦄ :=
  check.check_enum_member_check_using (check_view.complete_file valid) incoming

theorem check.attribute.attribute_problem_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n) :
    check.attribute.attribute_problem src x h ⦃ r =>
      check.attribute.report r = Full.AttributeCheck.result (specSource src) n ⦄ :=
  check.attribute.attribute_problem_using src (check_view.complete_file valid) incoming

theorem check.dialect.check_jsx_check_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n) (path : List Full.Ancestor) :
    check.dialect.check_jsx_check src x h ⦃ r =>
      r.duplicate.map specSpan = Full.DialectCheck.duplicate.run f.env ⟨n, path⟩ ∧
      r.empty.map specSpan = Full.DialectCheck.empty.run f.env ⟨n, path⟩ ∧
      r.comma.map specSpan = Full.DialectCheck.comma.run f.env ⟨n, path⟩ ⦄ :=
  check.dialect.check_jsx_check_using src (check_view.complete_file valid) incoming f.env rfl path

theorem check.dialect.check_angle_check_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor)
    (a : check.dialect.Angle) :
    check.dialect.check_angle_check x h info a ⦃ r => r.map specSpan = a.entry.run f.env ⟨n, path⟩ ⦄ :=
  check.dialect.check_angle_check_using (check_view.complete_file valid) incoming hdr f.env
    (congrArg file.FileKind.spec valid.fileKind) path a

theorem check.flow.check_switch_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.flow.check_switch src x h info ⦃ r =>
      r.map specSpan = Full.AbruptCheck.duplicate.run f.env ⟨n, path⟩ ⦄ :=
  check.flow.check_switch_using src (check_view.complete_file valid) incoming hdr f.env rfl
    (congrArg file.FileKind.spec valid.fileKind) path

theorem check.flow.check_throw_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.flow.check_throw x h info ⦃ r =>
      r.map specSpan = Full.AbruptCheck.lineBreak.run f.env ⟨n, path⟩ ⦄ :=
  check.flow.check_throw_using (check_view.complete_file valid) incoming hdr f.env path

theorem check.flow.check_control_flow_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.flow.check_control_flow src x h s ⦃ r => r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.flow.check_control_flow_using src (check_view.complete_file valid) incoming path f.env rfl
    (congrArg file.FileKind.spec valid.fileKind)

theorem check.flow.check_labels_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) {control : check.flow.Control}
    (seen : control.Rel f.env ⟨n, Full.CheckCursor.path fs⟩) :
    check.flow.check_labels src x h s control ⦃ r => r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.flow.check_labels_using src (check_view.complete_file valid) incoming path f.env rfl seen

theorem check.loop_head.check_loop_head_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.loop_head.check_loop_head src x h info s ⦃ r => r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.loop_head.check_loop_head_using src (check_view.complete_file valid) incoming hdr path f.env rfl
    (congrArg file.FileKind.spec valid.fileKind) valid.external_eq

theorem check.write.check_assignment_target_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.write.check_assignment_target src x h s ⦃ r => r.Rel
      (Full.WriteCheck.invalid.run f.env ⟨n, Full.CheckCursor.path fs⟩)
      (Full.WriteCheck.optional.run f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check.write.check_assignment_target_using src (check_view.complete_file valid) incoming path
    f.env rfl (congrArg file.FileKind.spec valid.fileKind)

theorem check.write.check_update_target_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.write.check_update_target src x h info ⦃ r => r.Rel
      (Full.WriteCheck.badUpdate.run f.env ⟨n, path⟩)
      (Full.WriteCheck.optionalUpdate.run f.env ⟨n, path⟩) ⦄ :=
  check.write.check_update_target_using src (check_view.complete_file valid) incoming hdr f.env rfl
    (congrArg file.FileKind.spec valid.fileKind) path

theorem check.reference.check_loop_target_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.reference.check_loop_target src x h info ⦃ r => r.Rel
      (Full.LoopCheck.invalid.run f.env ⟨n, path⟩) (Full.LoopCheck.optional.run f.env ⟨n, path⟩) ⦄ :=
  check.reference.check_loop_target_using src (check_view.complete_file valid) incoming hdr f.env rfl
    (congrArg file.FileKind.spec valid.fileKind) path

theorem check.operator.check_operator_check_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.operator.check_operator_check src x h info s ⦃ r =>
      r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.operator.check_operator_check_using src (check_view.complete_file valid)
    incoming hdr path f.env rfl (congrArg file.FileKind.spec valid.fileKind)

theorem check.meta.check_meta_check_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.meta.check_meta_check src x h info s ⦃ r =>
      r.view = Full.MetaCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.meta.check_meta_check_using src (check_view.complete_file valid) incoming hdr path f.env rfl

theorem check.super_check.check_super_check_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection src x).Path s fs) :
    check.super_check.check_super_check x h info s ⦃ r =>
      r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.super_check.check_super_check_using (check_view.complete_file valid) incoming hdr path f.env

theorem check.private_check.check_private_check_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.private_check.check_private_check src x h info s ⦃ r =>
      r.view = Full.PrivateCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.private_check.check_private_check_using src (check_view.complete_file valid) incoming hdr path f.env rfl

theorem check.suspension.check_await_check_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.suspension.check_await_check src x h info s ⦃ r =>
      r.view = Full.SuspensionCheck.waitRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.suspension.check_await_check_using src (check_view.complete_file valid) incoming hdr
    path f.env rfl (congrArg file.FileKind.spec valid.fileKind) valid.external_eq

theorem check.suspension.check_yield_check_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.suspension.check_yield_check src x h info ⦃ r =>
      r.map specSpan = Full.SuspensionCheck.yielded.run f.env ⟨n, path⟩ ⦄ :=
  check.suspension.check_yield_check_using src (check_view.complete_file valid) incoming hdr
    f.env rfl (congrArg file.FileKind.spec valid.fileKind) path

theorem check.suspension.check_parameter_default_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.suspension.check_parameter_default src x h info s ⦃ r =>
      r.view = Full.SuspensionCheck.defaultRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.suspension.check_parameter_default_using src (check_view.complete_file valid) incoming hdr
    path f.env rfl (congrArg file.FileKind.spec valid.fileKind)

theorem check.pattern.check_rest_pattern_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.pattern.check_rest_pattern src x h info s ⦃ r =>
      r.view = Full.PatternCheck.restRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.pattern.check_rest_pattern_using src (check_view.complete_file valid) incoming hdr
    path f.env rfl (congrArg file.FileKind.spec valid.fileKind)

theorem check.pattern.check_spread_pattern_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.pattern.check_spread_pattern src x h info s ⦃ r =>
      r.view = Full.PatternCheck.spreadRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.pattern.check_spread_pattern_using src (check_view.complete_file valid) incoming hdr
    path f.env rfl (congrArg file.FileKind.spec valid.fileKind)

theorem check.directives.check_directives_spec {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.directives.check_directives src x h info s ⦃ r =>
      r.view = Full.DirectiveCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.directives.check_directives_using (check_view.complete_file valid) incoming hdr
    path f.env rfl

theorem check.strict_names.check_strict_names_spec {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.strict_names.check_strict_names src x h info s ⦃ r =>
      r.view = Full.StrictCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.strict_names.check_strict_names_using (check_view.complete_file valid)
    incoming hdr path f.env rfl (congrArg file.FileKind.spec valid.fileKind) valid.external_eq

theorem check.field_check.check_fields_spec {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.field_check.check_fields src x h info s ⦃ r =>
      check_stack.AllHits r.problem (Full.ChoiceFieldCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      r.initializer.map specSpan =
        Full.Fields.unassigned.run f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  apply WP.spec_mono (check.field_check.check_fields_ready (check_view.complete_file valid) incoming hdr
    path f.env rfl (congrArg file.FileKind.spec valid.fileKind))
  exact fun _ hits => ⟨check_stack.Reports.exact_hits Full.ChoiceFieldCheck.registered hits.1, hits.2⟩

theorem check.object_check.check_objects_spec {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.object_check.check_objects src x h info s ⦃ r =>
      r.cover.map specSpan = Full.Objects.cover.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      check_stack.AllHits r.problem (Full.ChoiceObjectCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      r.optional.map specSpan = Full.Objects.optional.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.definite.map specSpan = Full.Objects.definite.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.private_name.map specSpan =
        Full.Objects.privateName.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.bigint_name.map specSpan =
        Full.Objects.bigintName.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.computed_comma.map specSpan =
        Full.Objects.computed.run f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  apply WP.spec_mono (check.object_check.check_objects_ready (check_view.complete_file valid)
    incoming hdr path f.env rfl)
  exact fun _ hits => ⟨hits.cover,
    check_stack.Reports.exact_hits Full.ChoiceObjectCheck.registered hits.problem,
    hits.optional, hits.definite, hits.secret, hits.bigint, hits.computed⟩

theorem check.variable_context.check_variable_context_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.variable_context.check_variable_context src x h info s ⦃ r =>
      r.view = Full.ResourceCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.variable_context.check_variable_context_using src (check_view.complete_file valid) incoming hdr
    path f.env rfl (congrArg file.FileKind.spec valid.fileKind) valid.external_eq

theorem check.variable_list.check_variable_list_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection src x).Path s fs) :
    check.variable_list.check_variable_list x h info s ⦃ r =>
      r.view = Full.VariableCheck.shapeRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.variable_list.check_variable_list_using (check_view.complete_file valid) incoming hdr
    path f.env

theorem check.variable_binding.check_variable_binding_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs) :
    check.variable_binding.check_variable_binding src x h info s ⦃ r =>
      r.view = Full.VariableCheck.bindingRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  check.variable_binding.check_variable_binding_using src (check_view.complete_file valid) incoming hdr
    path f.env rfl

theorem check.tuple.check_tuple_check_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.tuple.check_tuple_check x h info ⦃ r =>
      r.required.map specSpan = Full.TupleCheck.required.run f.env ⟨n, path⟩ ∧
      r.repeated.map specSpan = Full.TupleCheck.repeated.run f.env ⟨n, path⟩ ∧
      r.after_rest.map specSpan = Full.TupleCheck.afterRest.run f.env ⟨n, path⟩ ∧
      r.optional_rest.map specSpan = Full.TupleCheck.optional.run f.env ⟨n, path⟩ ∧
      r.trailing.map specSpan = Full.TupleCheck.trailing.run f.env ⟨n, path⟩ ∧
      r.misplaced.map specSpan = Full.TupleCheck.misplaced.run f.env ⟨n, path⟩ ⦄ :=
  check.tuple.check_tuple_check_using (check_view.complete_file valid) incoming hdr f.env path

theorem parser.full.checked.full_check_candidates_spec (src : Slice U8)
    {x : source_file.SourceFile} {kind : file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    {h : check_stack.Handle} {n : Full.Node} (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs)
    (entry : Option check_stack.Siblings) (known : ∀ e, entry = some e → e.Valid src x) :
    checked.Suite.candidates ⟨src, x⟩ h info s entry ⦃ r =>
      r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      ∃ tail, check_stack.Winner r.leaves.dialect tail ∧ tail.toList =
        (Full.rankedChecks Full.DialectCheck.active).filterMap
          (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  apply WP.spec_mono (checked.candidates_spec (check_view.complete_file valid) incoming hdr path f.env
    rfl (congrArg file.FileKind.spec valid.fileKind) valid.external_eq entry known)
  exact fun _ rel => ⟨rel, rel.suffix⟩

theorem check.regex.check_regex_spec (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (path : List Full.Ancestor) :
    check.regex.check_regex src x h info ⦃ r => check_stack.Winner r
      (Full.visitBest check.regex.log.entries f.env none ⟨n, path⟩) ⦄ := by
  rw [check.regex.log.visit_entries f.env ⟨n, path⟩ rfl]
  exact check.regex.check_regex_using src (check_view.complete_file valid) incoming hdr f.env rfl

theorem parser.full.checked.full_check_run_spec (src : Slice U8) (x : source_file.SourceFile) (limit : Usize)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f)
    (valid : x.Valid (specSource src) kind f) :
    checked.run src x limit ⦃ r => check_stack.CheckedPost limit.val f
      (Full.parseChecked (specSource src) kind.spec) r ⦄ :=
  checked.run_using src x limit (check_view.complete_file valid) parsed valid

theorem parser.full.checked.full_check_limit (src : Slice U8) (x : source_file.SourceFile)
    (limit : Usize) {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) :
    checked.run src x limit ⦃ r =>
      (∃ best, r = .Ok best ∧ check_stack.Winner best f.check) ↔
        ∀ v ∈ f.tree.visits [], v.path.length ≤ limit.val ⦄ := by
  obtain ⟨loop, unroll, eq⟩ := checked.run_generates src x limit
  rw [eq]
  have sound := checked.group_sound (check_view.complete_file valid) f.env rfl
    (congrArg file.FileKind.spec valid.fileKind) valid.external_eq rfl
  rw [← Full.rankedChecks_all] at sound
  have result := check_stack.walk_spec unroll sound (checked.known_empty src x)
    (check_view.root valid)
  rw [Full.checkActive_all] at result
  exact WP.spec_mono result fun _ post => post.bounded

end seedbed_typescript
