import Proofs.TypeScript.Parser.DriverChainApply
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t u : full.Parser}

private theorem first_lt {src : Full.Read.Input} {depth pos stop : Nat} {ctx : Initial.Context}
    {c : Initial.Chain Full.Node} {tr : Initial.Derivation}
    (hit : Full.Read.run (Full.incremental Full.driverRules) src depth .optional_chain ctx pos =
      .hit c stop tr) : pos < c.first.stop := by
  have full := Full.Read.incremental_full (src := src) (r := .optional_chain) (depth := depth)
    (ctx := ctx) (pos := pos) (small := Full.driverRules) (by intro k; rw [hit]; simp)
  rw [full] at hit
  cases depth with
  | zero => cases hit
  | succ => exact (Full.optionalChain_order hit).1

theorem Ready.after_chain_spec (h : p.Ready t) (recur : p.Recur)
    (more : full.Extends t u) {parts : full.Chain} {c : Initial.Chain Full.Node}
    {stop : Nat} {tr : Initial.Derivation}
    (hit : p.read .optional_chain p.ctx p.cursor = .hit c stop tr)
    (rel : full.ChainRel p.source u parts c stop)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    after_chain p.src u p.input (.Ok (.Chain parts)) ⦃ next out =>
      p.sends (.hit (.inr c) stop
        { tr with marks := ⟨.left_hand_side, "optional", p.cursor, stop⟩ :: tr.marks }) next out ⦄ := by
  have progress := Full.Read.incremental_progress (r := .optional_chain) rfl h.bounds.2 hit
  have remaining := Full.access_remaining p.enough progress.1 progress.2
  simp only [after_chain, p.context]
  apply WP.spec_bind (chain.apply_spec (ctx := p.ctx) more.2.1 p.wide (h.rel.grow more) rel
    (first_lt hit))
  rintro ⟨r, out⟩ ⟨ext, same, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨(h.ext.trans more).trans ext, Or.inl size⟩
  let trace := p.first.append
    { tr with marks := ⟨.left_hand_side, "optional", p.cursor, stop⟩ :: tr.marks }
  have log : out.log.tokens.map specToken = p.s.log.tokens.map specToken ++ trace.tokens := by
    simp [same, tokens, h.tokens, Initial.Derivation.append, trace]
  have next := recur out item _ trace ((h.ext.trans more).trans ext)
    ⟨rfl, result.2⟩ log (by rw [← result.1]; exact remaining)
  rw [← result.1] at next
  simp only [sends, output, finish, ite_eq_right (Nat.not_le.mpr progress.1),
    Full.prependReply_append]
  exact next

end seedbed_typescript.parser.driver.member.Path
