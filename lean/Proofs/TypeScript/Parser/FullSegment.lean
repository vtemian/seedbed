import Proofs.TypeScript.Parser.FullProperty
import Spec.TypeScript.Full.ReadNamedEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named

open Spec.TypeScript

theorem segment_post {src : Source} {s out : full.Parser} {log : trace.Trace}
    {dot : token.Token} {r : core.result.Result full.Parsed error.ParseError}
    {answer : Initial.Reply Full.Node} (owner : Rule) (pos : Nat)
    (hv : log.Valid) (ht : log.entries = s.log.entries ++ [trace.blank dot])
    (noMiss : answer ≠ .fail .miss) (h : full.NodePost src { s with log } r out answer)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    full.NodePost src s r out (Full.dotFinish owner pos (specToken dot) answer) := by
  obtain ⟨ext, post⟩ := h
  refine ⟨(full.Extends.append_log (s := s) hv ht).trans ext, ?_⟩
  cases r with
  | Err e =>
    cases e
    case Miss => exact False.elim (noMiss post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨v, stop, tr, rfl, rel, tokens⟩ := post
    refine ⟨v, stop, ⟨specToken dot :: tr.tokens,
      ⟨owner, "dot", pos, stop⟩ :: tr.marks⟩, rfl, rel, ?_⟩
    rw [Initial.Derivation.observed_clear _ _ _ _ _ _ quiet.1 quiet.2]
    simpa [ht] using tokens

theorem read_namespace_segment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_namespace_segment src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .namespace_segment ctx q.pos.val) ⦄ := by
  unfold read_namespace_segment
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_namespace_segment, Full.Read.namespaceSegmentReply, hm]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok dot =>
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
        show (specToken dot).kind = specTokenKind dot.kind by rfl,
        show specTokenKind .Dot = .dot by rfl]
      by_cases hk : specTokenKind dot.kind = .dot
      · simp only [ite_eq_left hk]
        step as ⟨i, hi⟩
        have eq : d = i.val := by scalar_tac
        rw [eq]
        step with trace.Trace.push_entries s.log dot h as ⟨r, l, hl⟩
        rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        apply WP.spec_mono (keyword_head.read_required_property_spec src { s with log := l }
          { q with pos := dot.span.stop, depth := i } ctx hm hc hv h32)
        rintro ⟨_, _⟩ post
        exact segment_post .namespace_segment q.pos.val hv ht (Full.Read.requiredProperty_committed _) post
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_namespace_segment_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_namespace_segment src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .namespace_segment ctx q.pos.val) ⦄ := by
  rw [parse_namespace_segment]
  simpa only [reader.Input.run_plain] using
    read_namespace_segment_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.named
