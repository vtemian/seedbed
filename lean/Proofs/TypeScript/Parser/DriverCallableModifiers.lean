import Proofs.TypeScript.Parser.DriverCallableBinding
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}

theorem Looking.modifiers_spec (h : Looking src s t lead ctx) (pos : Usize) :
    let call := Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val
    Delivers src (lead.q.depth.val + 1) (cursorPost src lead.q.pos.val s (afterLook src lead ctx
      (Full.functionAfterModifiers (specSource src) ctx pos.val call
        (call .modifier_list (ctx.enter .typeProbe) pos.val))))
      (.Call (.Items .ModifierList) {lead.q with pos, context := {lead.q.context with type_probe := true}}
        (.Callable (.Modifiers lead pos))) t := by
  intro call
  let child := {lead.q with pos, context := {lead.q.context with type_probe := true}}
  have mode := (Initial.Context.enter_mode ctx .typeProbe).trans h.mode
  have hc : child.context = full.project (ctx.enter .typeProbe) := by
    simp only [child, h.context]
    rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t child (.Items .ModifierList) (ctx.enter .typeProbe) rfl mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.ItemsValue (specSource src)) t r u
    (call .modifier_list (ctx.enter .typeProbe) pos.val) at post
  obtain ⟨more, reply⟩ := post
  have ready := h.grow more
  cases r with
  | Ok x =>
    obtain ⟨mods, _, tr, hit, ⟨items, rfl, rfl, _⟩, _⟩ := reply
    rw [hit]
    simp only [driver.resume, resume]
    exact ready.name_spec items.span.stop
  | Err err =>
    cases err with
    | Pending target =>
      rw [reply.2]
      simp only [driver.resume, resume]
      exact ready.speculative_spec (e := .Pending target) (why := .pending (rule.decode target)) rfl
    | Parse e =>
      cases e <;> simp only [driver.resume, resume]
      case TooLarge => exact ready.speculative_large reply
      case Miss =>
        rw [reply.2]
        exact ready.name_spec pos
      all_goals rw [reply]
      case Lexical problem =>
        exact ready.speculative_spec (e := .Parse (.Lexical problem))
          (why := .lexical (specLexError problem)) rfl
      case SyntaxError offset =>
        exact ready.speculative_spec (e := .Parse (.SyntaxError offset))
          (why := .syntaxError offset.val) rfl
      case Exhausted =>
        exact ready.speculative_spec (e := .Parse .Exhausted) (why := .exhausted) rfl

end seedbed_typescript.parser.driver.callable
