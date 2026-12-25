import Proofs.TypeScript.Parser.DriverSeriesFallback
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {depth start : Nat} {pos : Usize} {done : NReply → NReply}

private theorem collect_choice (ctx : Initial.Context) (pos : Nat)
    (a b other : NReply) :
    Initial.cutReply pos (Initial.choiceReply
      (Full.TypeSeries.checked ctx pos (Initial.choiceReply a b)) other) =
      tryCallable ctx pos (Initial.choiceReply (Full.TypeSeries.checked ctx pos b) other) a := by
  cases a with
  | fail why => cases why <;> rfl
  | hit =>
    cases hp : ctx.flags.typeProbe <;>
      simp [tryCallable, Full.TypeSeries.checked, Initial.choiceReply, hp]

theorem Ready.operand_spec [src.Fresh] (h : Ready src s t head ctx depth start pos done) :
    Goal src s depth start (done (head.level.spec.operand src.spec ctx (calls src depth) pos.val))
      (ask head pos .FunctionType (.Function pos)) t := by
  rw [Full.TypeSeries.operand, collect_choice]
  let rest : NReply := alternative src head ctx depth pos
  let ctor := nodeRun src.spec depth .ConstructorType ctx pos.val
  let other := Initial.choiceReply (Full.TypeSeries.checked ctx pos.val ctor) rest
  apply h.callable .FunctionType (.Function pos) rfl rfl (.inl rfl) other
  intro u moved
  simp only [retry, request_eq, Std.bind_ok, WP.spec_ok]
  apply moved.callable .ConstructorType (.Constructor pos) rfl rfl (.inr rfl) rest
  intro v later
  exact later.fallback_spec

theorem separate_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (depth start : Nat) (op : token.Token) (done : NReply → NReply) (ext : full.Extends s t)
    (after : ∀ u, full.Extends t u → u.log.entries = t.log.entries ++ [trace.blank op] →
      Ready src s u head ctx depth start op.span.stop done) :
    separate t head op ⦃ next u => Goal src s depth start (done (head.level.spec.operand
      src.spec ctx (calls src depth) op.span.stop.val)) next u ⦄ := by
  unfold separate
  step with trace.Trace.push_entries t.log op ext.2.1 as ⟨r, log, pushed⟩
  rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, valid, _, tokens⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
  simp only [request_eq, Std.bind_ok, WP.spec_ok]
  exact (after { t with log } (full.Extends.append_log valid tokens) tokens).operand_spec

end seedbed_typescript.parser.driver.type_series
