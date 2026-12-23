import Proofs.TypeScript.Parser.DriverTypeCursor
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.TypeAliasBodyRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_alias_body

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .type_alias_body ctx q.pos.val)) next t ⦄ := by
  have other : Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.aliasFallback ctx q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)))
      (.Call (.Node .«Type») q .Forward) s := by
    unfold Full.aliasFallback
    exact Delivers.forward (ih s q (.Node .«Type») ctx rfl hm hc h)
  rw [start, Full.run_incremental_type_alias_body _ rfl, Full.typeAliasBodyReply]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro first hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases first with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := primary.scanned_bounds (x := x) hs.symm
    simp only [kind_ne, Std.bind_ok, specScan, show specTokenKind .KwIntrinsic = .kwIntrinsic by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases key : specTokenKind x.kind = .kwIntrinsic
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, fallback, Std.bind_ok, WP.spec_ok]
      exact other
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (scanner.scan_correct src x.span.stop .Normal s.mode)
    intro following hn
    simp only [specGoal, ← hm] at hn
    erw [← hn]
    cases following with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok y =>
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
        show specTokenKind .Dot = .dot by rfl, show (specToken y).kind = specTokenKind y.kind by rfl]
      by_cases dot : specTokenKind y.kind = .dot
      · simp only [ite_eq_left dot, fallback, Std.bind_ok, WP.spec_ok]
        exact other
      simp only [ite_eq_right dot, hc, type_word.invalid_escape_eq, Std.bind_ok]
      by_cases bad : (!ctx.flags.typeProbe &&
          ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
      · simp only [ite_eq_left bad, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_right bad]
      have decode : full.decodeNode (specSource src) (full.decode (specSource src) s.nodes.val)
          ⟨x.span, full.project ctx, .IntrinsicKeyword⟩ =
          some (Full.Node.inContext ctx (specSpan x.span) .intrinsicKeyword .nil) := by
        rw [full.decodeNode, ite_eq_left bounds]
        rfl
      step with primary.record_spec (x := x) (marks :=
        [⟨.type_alias_body, "intrinsic", q.pos.val, x.span.stop.val⟩]) h h32 decode rfl
        as ⟨r, out, answer⟩
      obtain ⟨ext, post⟩ := answer
      cases r with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, post⟩
      | Ok p =>
        rw [WP.spec_ok]
        obtain ⟨v, stop, tr, hit, relation, tokens⟩ := post
        exact Delivers.done ⟨ext, v, stop, tr, hit, Or.inl ⟨p, rfl, relation⟩, tokens⟩

end seedbed_typescript.parser.driver.type_alias_body
