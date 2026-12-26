import Proofs.TypeScript.Check.FullContainer
import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Check.FullOperandScan
import Spec.TypeScript.Full.CheckSuspensionRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.suspension

open Spec.TypeScript
open parser.full check_stack check_view source_file

def AwaitHits.view (hits : AwaitHits) : Full.SuspensionCheck.Waits :=
  ⟨hits.context.map specSpan, hits.in_static.map specSpan, hits.script.map specSpan⟩

def DefaultHits.view (hits : DefaultHits) : Full.SuspensionCheck.Defaults :=
  ⟨hits.awaits.map specSpan, hits.yields.map specSpan⟩

def Step.view : Step → Full.SuspensionCheck.Step
  | .Stop => .stop
  | .Found => .found
  | .Next b => .next b

def Route.view : Route → Full.SuspensionCheck.Route
  | .Await => .awaitValue
  | .Yield => .yieldValue
  | .Other => .other

def Fault.view : Fault → Full.SuspensionCheck.Fault
  | .Allowed => .allowed
  | .Context => .context
  | .Static => .static
  | .Script => .script

private theorem boundary_eq (t : Tag) : boundary t = ok (Full.SuspensionCheck.boundary t.view) := by
  simp only [boundary, signatures.signature_eq, Std.bind_ok, Full.SuspensionCheck.boundary]
  cases t <;> rfl

private theorem static_block_eq (t : Tag) :
    static_block t = ok (t.view == .classStaticBlockDeclaration) := by
  cases t <;> rfl

private theorem parameter_eq (t : Tag) : parameter t = ok (t.view == .parameter) := by
  cases t <;> rfl

private theorem element_eq (t : Tag) : element t = ok (t.view == .bindingElement) := by
  cases t <;> rfl

private theorem waiting_eq (t : Tag) : waiting t = ok (t.view == .awaitExpression) := by
  cases t <;> rfl

private theorem yielding_eq (t : Tag) : yielding t = ok (t.view == .yieldExpression) := by
  cases t <;> rfl

private theorem suspends_eq (t : Tag) :
    suspends t = ok (Full.SuspensionCheck.suspends t.view) := by
  simp only [suspends, waiting_eq, yielding_eq, Std.bind_ok, Full.SuspensionCheck.suspends]
  cases t.view == .awaitExpression <;> rfl

private theorem route_spec (t : Tag) :
    route t ⦃ r => r.view = Full.SuspensionCheck.route t.view ⦄ := by
  cases t <;> simp only [route, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem step_spec (t : Tag) (binding initial : Bool) :
    step t binding initial ⦃ r => r.view =
      Full.SuspensionCheck.step t.view binding initial ⦄ := by
  simp only [step, Full.SuspensionCheck.step, boundary_eq, parameter_eq, element_eq, Std.bind_ok]
  rcases Bool.eq_false_or_eq_true (Full.SuspensionCheck.boundary t.view) with a | a <;>
    rcases Bool.eq_false_or_eq_true (t.view == .parameter) with b | b <;>
    rcases Bool.eq_false_or_eq_true (t.view == .bindingElement) with c | c <;>
    cases binding <;> cases initial <;>
    simp only [a, b, c, Bool.false_eq_true, ↓reduceIte] <;> exact (WP.spec_ok _).mpr rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {s : Stack}
    {fs : List Full.CheckCursor.Frame}

private theorem inside_default_loop_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (binding : Bool) (i : Usize) :
    inside_default_loop x s binding i ⦃ r => r =
      Full.SuspensionCheck.inside binding ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [inside_default_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.SuspensionCheck.inside,
      Full.SuspensionCheck.insideStep]
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
    obtain ⟨parent, role⟩ := ancestor
    cases valid with
    | some present key =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [site.role_eq key 7#usize "initializer" rfl, Std.bind_ok]
      apply WP.spec_bind (step_spec info.tag binding (role == "initializer"))
      intro move eq
      rw [hdr.tag] at eq
      rw [← eq]
      cases move with
      | Stop | Found => exact (WP.spec_ok _).mpr rfl
      | Next next =>
        dsimp only [Step.view]
        step as ⟨j, hj⟩
        rw [← hj]
        exact inside_default_loop_spec all path next j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

private theorem in_static_loop_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (i : Usize) :
    in_static_loop x s i ⦃ r => r =
      Full.SuspensionCheck.staticScope ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [in_static_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    apply WP.spec_bind (signatures.parent_spec path i)
    rw [List.drop_eq_getElem_cons inside, Full.SuspensionCheck.staticScope, List.head?_cons,
      Option.map_some]
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor
    intro owner found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [boundary_eq, static_block_eq, hdr.tag, Std.bind_ok]
      split
      next => exact (WP.spec_ok _).mpr rfl
      next =>
        split
        next => exact (WP.spec_ok _).mpr rfl
        next =>
          step as ⟨j, hj⟩
          rw [← hj]
          exact in_static_loop_spec all path j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

private theorem fault_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (n : Full.Node) (env : Full.CheckEnv) (external : x.external.isSome = env.externalModule) :
    fault x s n.flags.awaitContext ⦃ r => r.view =
      Full.SuspensionCheck.fault env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [fault, Full.SuspensionCheck.fault]
  apply WP.spec_bind (in_static_loop_spec all path 0#usize)
  rintro _ rfl
  rw [show (0#usize).val = 0 from rfl, List.drop_zero]
  split
  next => exact (WP.spec_ok _).mpr rfl
  next =>
    dsimp only
    cases n.flags.awaitContext with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (container.top_level_spec all path n)
      rintro _ rfl
      cases (Full.Visit.mk n (Full.CheckCursor.path fs)).topLevel with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        rw [SourceFile.indicator, Std.bind_ok]
        change (if x.external.isSome then _ else _) ⦃ _ ⦄
        rw [external]
        cases env.externalModule <;> exact (WP.spec_ok _).mpr rfl

theorem check_await_check_using (src : Slice U8)
    (all : Complete (specSource src) x) (seen : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (external : x.external.isSome = env.externalModule) :
    check_await_check src x h s ⦃ r =>
      r.view = Full.SuspensionCheck.waitRuns env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_await_check, Full.SuspensionCheck.waits_eq, Full.SuspensionCheck.waits]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [waiting_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .awaitExpression with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    have flag : info.flags.await_context = n.flags.awaitContext :=
      congrArg Full.Flags.awaitContext hdr.flags
    have start : info.span.start.val = n.span.start := congrArg Span.start hdr.span
    simp only [↓reduceIte, flag]
    apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
    intro word hw
    rw [start] at hw
    rw [← hw, ← hdr.span]
    apply WP.spec_bind (fault_spec all path n env external)
    intro code eq
    rw [← eq]
    cases code <;> exact (WP.spec_ok _).mpr rfl

theorem check_yield_check_using (src : Slice U8)
    (all : Complete (specSource src) x) (seen : At (specSource src) x h n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (path : List Full.Ancestor) :
    check_yield_check src x h ⦃ r =>
      r.map specSpan = Full.SuspensionCheck.yielded.run env ⟨n, path⟩ ⦄ := by
  rw [check_yield_check, Full.SuspensionCheck.yields_eq, Full.SuspensionCheck.yields]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  have flag : info.flags.yield_context = n.flags.yieldContext :=
    congrArg Full.Flags.yieldContext hdr.flags
  have start : info.span.start.val = n.span.start := congrArg Span.start hdr.span
  simp only [yielding_eq, hdr.tag, flag, Std.bind_ok]
  cases n.kind == .yieldExpression with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.flags.yieldContext with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      have read := operand.token_at_spec src x info.span.start env bytes kind
      rw [start] at read
      exact read

private theorem defaults_spec (src : Slice U8) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    defaults src x info ⦃ r => r.view =
      Full.SuspensionCheck.defaultAt env n (Full.SuspensionCheck.route n.kind) ⦄ := by
  rw [defaults]
  apply WP.spec_bind (route_spec info.tag)
  intro way eq
  rw [hdr.tag] at eq
  rw [← eq]
  cases way with
  | Await => exact (WP.spec_ok _).mpr (congrArg (fun p => (⟨some p, none⟩ : Full.SuspensionCheck.Defaults)) hdr.span)
  | Other => exact (WP.spec_ok _).mpr rfl
  | Yield =>
    apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
    intro word hw
    rw [show info.span.start.val = n.span.start from congrArg Span.start hdr.span] at hw
    exact (WP.spec_ok _).mpr (congrArg (fun p => (⟨none, p⟩ : Full.SuspensionCheck.Defaults)) hw)

theorem check_parameter_default_using (src : Slice U8)
    (all : Complete (specSource src) x) (seen : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_parameter_default src x h s ⦃ r =>
      r.view = Full.SuspensionCheck.defaultRuns env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_parameter_default, Full.SuspensionCheck.defaults_eq, Full.SuspensionCheck.defaults]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [suspends_eq, hdr.tag, Std.bind_ok]
  cases Full.SuspensionCheck.suspends n.kind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    have within := inside_default_loop_spec all path false 0#usize
    rw [show (0#usize).val = 0 from rfl, List.drop_zero] at within
    apply WP.spec_bind within
    rintro _ rfl
    cases Full.SuspensionCheck.inside false (Full.CheckCursor.path fs) with
    | false => exact (WP.spec_ok _).mpr rfl
    | true => exact defaults_spec src hdr env bytes kind

end seedbed_typescript.check.suspension
