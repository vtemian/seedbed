import Proofs.TypeScript.Parser.DriverProbeLoop
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post} {tr : Initial.Derivation}

private theorem comma_agrees (src : Source) (ctx : Initial.Context) (pos : Nat) :
    match Full.namedCommaReply src ctx pos with
    | .fail .miss => Full.probeParameterComma src ctx none pos = .hit (none, none) pos {}
    | .fail why => Full.probeParameterComma src ctx none pos = .fail why
    | .hit _ stop trace => ∃ c, Full.probeParameterComma src ctx none pos =
        .hit (none, some c) stop trace := by
  unfold Full.namedCommaReply Full.namedCommaToken Full.probeParameterComma Full.probeOptionalToken
  cases Initial.scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .comma
    · simp only [ite_eq_left h]
      exact ⟨t, rfl⟩
    · simp only [ite_eq_right h]

theorem Loop.separator_spec (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (eq : read src head ctx = Initial.prependReply tr
      (Full.probeParameterComma (specSource src) ctx none pos.val)) :
    separator src t head pos ⦃ k u => Goal src head post k u ⦄ := by
  have agree := comma_agrees (specSource src) ctx pos.val
  unfold separator
  step with named_list.named_comma_spec src t pos ctx (l.mode ext) ext.2.1 as ⟨r, u, result⟩
  obtain ⟨more, reply⟩ := result
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [reply.2] at agree
      rw [agree] at eq
      exact l.skip (tr := tr.append {}) (comma := none) grow
        (by simp [groups.recorded, Initial.Derivation.append, reply.1]; exact ht) pos eq
    all_goals
      simp only [failed, Std.bind_ok, WP.spec_ok]
      refine l.onError grow (by intro bad; cases bad) ?_
    case TooLarge => exact reply
    all_goals
      rw [reply] at agree
      rw [eq, agree]
      rfl
  | Ok stop =>
    obtain ⟨_, _, last, hit, ⟨rfl, rfl⟩, tokens⟩ := reply
    rw [hit] at agree
    obtain ⟨comma, hc⟩ := agree
    rw [hc] at eq
    exact l.skip (comma := some comma) grow (groups.recorded_append (rest := last) ht tokens) stop eq

end seedbed_typescript.parser.driver.parameter_probe
