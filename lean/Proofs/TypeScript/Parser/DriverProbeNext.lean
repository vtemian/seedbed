import Proofs.TypeScript.Parser.DriverProbeMissing
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

variable {ctx : Initial.Context} {items : Initial.Items Full.Node} {v : Full.Node}

private theorem comma_map {source : Full.Read.Input} {pos : Nat} :
    Full.commaAfterReply source ctx items v pos =
      match Full.probeParameterComma source ctx (some v) pos with
      | .fail why => .fail why
      | .hit entry q tr => .hit (Full.pushProbeParameter items entry q) q tr := by
  unfold Full.commaAfterReply Full.Read.namedCommaReply Full.Read.namedCommaToken
    Full.probeParameterComma Full.probeOptionalToken
  cases Initial.Doc.Reader.scan ⟨ctx.mode, source.entry⟩ source.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .comma <;> simp only [h, ↓reduceIte] <;> rfl

private theorem comma_hit {source : Full.Read.Input} {pos stop : Nat} {done : Initial.Items Full.Node}
    {tr : Initial.Derivation} (hit : Full.commaAfterReply source ctx items v pos = .hit done stop tr) :
    ∃ comma, Full.probeParameterComma source ctx (some v) pos =
      .hit (some v, comma) stop tr ∧ done = Full.pushProbeParameter items (some v, comma) stop := by
  rw [comma_map] at hit
  unfold Full.probeParameterComma at hit ⊢
  cases h : Full.probeOptionalToken source ctx pos .comma with
  | fail why => rw [h] at hit; cases hit
  | hit comma q marks =>
    rw [h] at hit
    cases hit
    exact ⟨comma, rfl, rfl⟩

private theorem comma_fail {source : Full.Read.Input} {pos : Nat} {why : Initial.Failure}
    (failed : Full.commaAfterReply source ctx items v pos = .fail why) :
    Full.probeParameterComma source ctx (some v) pos = .fail why := by
  rw [comma_map] at failed
  split at failed
  next _ h => cases failed; exact h
  · contradiction

variable {src : reader.Input} {s t : full.Parser} {head : Head} {post : Post}

private theorem Loop.afterParameter [src.Fresh] (l : Loop src s head ctx items post)
    {item : full.Parsed} {first : Initial.Derivation} (ext : full.Extends s t)
    (ht : groups.recorded s t first)
    (rel : full.NodeRel src.spec t item v item.span.stop.val)
    (hit : runAt src head .parameter ctx head.items.span.stop.val = .hit v item.span.stop.val first) :
    parameter_probe.resume src t .Parameter head (.Ok (.Node item))
      ⦃ k u => Goal src head post k u ⦄ := by
  have lt := (Full.Read.incremental_progress (r := .parameter) rfl l.data.rel.bounds.2 hit).1
  have eq : read src head ctx = Initial.prependReply first
      (Full.probeParameterComma src.spec ctx (some v) item.span.stop.val) := by
    unfold runAt at hit
    rw [read, Full.probeParameterRead, hit]
    rfl
  simp only [parameter_probe.resume, cursor.unpack, Std.bind_ok]
  step with list.comma_spec src t head item ctx (l.mode ext) ext.2.1
    (l.data.grow ext) rel lt as ⟨r, out, answer⟩
  obtain ⟨more, result⟩ := answer
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    cases e
    case Miss => exact False.elim (Full.commaAfterReply_committed result.2)
    all_goals refine l.onError grow (by intro bad; cases bad) ?_
    case TooLarge => exact result
    all_goals rw [eq, comma_fail result]; rfl
  | Ok after =>
    obtain ⟨done, stop, marks, doneHit, valid, tokens⟩ := result
    obtain ⟨comma, sep, rfl⟩ := comma_hit doneHit
    refine l.onHit (entry := (some v, comma)) (stop := stop) grow
      (groups.recorded_append (rest := marks) ht tokens) ?_ valid
    rw [eq, sep]
    rfl

theorem Loop.next_spec [src.Fresh] (l : Loop src s head ctx items post) :
    (do let k ← next head; ok (k, s)) ⦃ k u => Goal src head post k u ⦄ := by
  simp only [next, child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (l.children s ⟨head.items.span.stop, head.depth, head.context⟩
      (.Node .Parameter) ctx rfl l.hm l.hc l.valid)
  intro r t result
  change dispatch.StagePost (NodeValue src.spec) s r t
    (runAt src head .parameter ctx head.items.span.stop.val) at result
  unfold runAt at result
  obtain ⟨ext, reply⟩ := result
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume_parameter, parameter_probe.resume]
      exact l.onPending ext (by rw [read, Full.probeParameterRead, reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume_parameter, parameter_probe.resume, WP.spec_ok]
      case Miss =>
        apply l.missing_spec ext reply.1
        rw [read, Full.probeParameterRead, reply.2]
        rfl
      all_goals refine l.onError ext (by intro bad; cases bad) ?_
      case TooLarge => exact reply
      all_goals rw [read, Full.probeParameterRead, reply]; rfl
  | Ok value =>
    obtain ⟨n, _, first, hit, ⟨item, rfl, rfl, span, means⟩, tokens⟩ := reply
    rw [driver.resume, resume_parameter]
    exact l.afterParameter (v := n) (item := item) (first := first) ext tokens
      ⟨rfl, span, means⟩ hit

end seedbed_typescript.parser.driver.parameter_probe
