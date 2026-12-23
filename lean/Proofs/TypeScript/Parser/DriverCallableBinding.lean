import Proofs.TypeScript.Parser.DriverCallableSelected
import Proofs.TypeScript.Parser.FullNamesInspect
import Proofs.TypeScript.Parser.FullNamesScan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}

private theorem binding_eq (h : Looking src s t lead ctx) (base : Usize)
    (n : full.Parsed) (v : Full.Node) (good : full.Means (specSource src) t n.id v) :
    resume src t (.Binding lead base) (.Ok (.Node n)) =
      selected t lead (Full.completeParameterName ctx v &&
        Full.functionSuffixAhead (specSource src) ctx n.span.stop.val) := by
  have probe : lead.q.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
  obtain ⟨_, checked, rfl⟩ := file.result_of_spec (full.names.complete_spec
    @full.names.inspect_spec full.names.inspect_total base good)
  simp only [resume, probe, checked, suffix_eq src t.mode ctx n.span.stop h.mode,
    Std.bind_ok, Full.completeParameterName_eq]
  cases ctx.flags.typeProbe <;> cases v.completeNames <;>
    cases Full.functionSuffixAhead (specSource src) ctx n.span.stop.val <;> rfl

private theorem Looking.binding_error (h : Looking src s t lead ctx) (base : Usize)
    {e : dispatch.StageError} {why : Initial.Failure} (agree : StageFailure e why) :
    resume src t (.Binding lead base) (.Err e) ⦃ next out =>
      Delivers src (lead.q.depth.val + 1) (nodePost src s (afterLook src lead ctx
        (Full.functionAfterBinding (specSource src) ctx (.fail why)))) next out ⦄ :=
  h.speculative_spec agree

private theorem Looking.binding_spec (h : Looking src s t lead ctx) (base : Usize)
    {r : Reply} {child : Initial.Reply Full.Node} (post : nodePost src t child r u) :
    resume src u (.Binding lead base) r ⦃ next out =>
      Delivers src (lead.q.depth.val + 1) (nodePost src s (afterLook src lead ctx
        (Full.functionAfterBinding (specSource src) ctx child))) next out ⦄ := by
  obtain ⟨ext, answer⟩ := post
  have more := h.grow ext
  cases r with
  | Err e =>
    cases e with
    | Pending target =>
      rw [answer.2]
      exact more.binding_error base (e := .Pending target) (why := .pending (rule.decode target)) rfl
    | Parse reason =>
      cases reason
      case TooLarge => exact more.speculative_large answer
      case Miss =>
        rw [answer.2]
        exact more.binding_error base (e := .Parse .Miss) (why := .miss) rfl
      case Exhausted =>
        rw [answer]
        exact more.binding_error base (e := .Parse .Exhausted) (why := .exhausted) rfl
      case Lexical problem =>
        rw [answer]
        exact more.binding_error base (e := .Parse (.Lexical problem))
          (why := .lexical (specLexError problem)) rfl
      case SyntaxError offset =>
        rw [answer]
        exact more.binding_error base (e := .Parse (.SyntaxError offset))
          (why := .syntaxError offset.val) rfl
  | Ok x =>
    obtain ⟨v, _, _, hit, ⟨n, rfl, rfl, _, good⟩, _⟩ := answer
    rw [hit, binding_eq more base n v good, Full.functionAfterBinding]
    exact more.selected_spec _

theorem Looking.name_spec (h : Looking src s t lead ctx) (pos : Usize) :
    «name» src t lead pos ⦃ next u => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (afterLook src lead ctx (Full.functionNameIssue (specSource src) ctx pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val)))) next u ⦄ := by
  unfold «name» Full.functionNameIssue
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err => exact h.selected_spec false
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwThis = .kwThis by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl]
    by_cases thisName : specTokenKind x.kind = .kwThis
    · simp only [ite_eq_left thisName, suffix_eq src t.mode ctx x.span.stop h.mode, Std.bind_ok]
      exact h.selected_spec _
    simp only [ite_eq_right thisName, full.names.checkpoint_eq, Std.bind_ok, WP.spec_ok]
    let q := { lead.q with pos }
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t q (.Node .BindingName) ctx rfl h.mode h.context h.ext.2.1)
    intro r u post
    rw [driver.resume]
    exact h.binding_spec t.nodes.len post

end seedbed_typescript.parser.driver.callable
