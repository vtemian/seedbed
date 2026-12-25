import Proofs.TypeScript.Parser.DriverAngleState
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript
open list (Head)

variable {src : reader.Input} {s t : full.Parser} {depth : Nat} {ctx : Initial.Context}
  {head : Head} {items : Initial.Items Full.Node} {first : Initial.Derivation}

private theorem committed [src.Fresh] (ready : Ready src s t depth ctx head items first)
    (right : token.Token)
    (bounds : head.items.span.stop.val ≤ right.span.stop.val ∧
      right.span.stop.val ≤ src.spec.bytes.length)
    {tr : Initial.Derivation}
    (tokens : tr.observed = first.observed ++ Full.HintReport.atom (specToken right)) :
    commit t head right ⦃ next u => Delivers src (depth + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (.hit ⟨⟨head.start.val, right.span.stop.val⟩, items⟩ right.span.stop.val tr)) next u ⦄ := by
  unfold commit
  step with trace.Trace.push_entries t.log right ready.ext.2.1 as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ready.ext,
      Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ready.ext.2.1))⟩
  have ext := full.Extends.append_log (s := t) hv ht
  let span : text.Span := ⟨head.start, right.span.stop⟩
  change ok (Step.Done (.Ok (.Delimited span head.items)), { t with log }) ⦃ next u => _ ⦄
  rw [WP.spec_ok]
  apply Delivers.done
  refine ⟨ready.ext.trans ext, _, _, _, rfl,
    ⟨_, _, rfl, ⟨rfl, rfl, ready.valid.lo, bounds.1, bounds.2, ready.valid.rel⟩⟩, ?_⟩
  simp [ht, tokens, ready.tokens]

private theorem resolve_follow {p : Nat} {v : Full.Delimited} {tr : Initial.Derivation} :
    Full.typeProbeReply src.spec ctx (.hit v p tr) =
      match followLabel src.spec ctx p with
      | none => .fail .miss
      | some label => .hit v p {tr with marks := tr.marks ++
          [⟨.type_arguments_in_expression, label, p, p⟩]} := by
  rw [Full.typeProbeReply, followLabel]
  cases Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes p .normal with
  | error => rfl
  | ok t => cases Full.typeFollowLabel src.spec ctx t <;> rfl

private def closeGoal : Site → token.Goal
  | .«Type» => .TypeDelimiter
  | .Expression => .Normal

private theorem close_goal_eq (site : Site) : close_goal site = ok (closeGoal site) := by
  cases site <;> rfl

private theorem specGoal_eq (site : Site) : specGoal (closeGoal site) = site.site.goal := by
  cases site <;> rfl

theorem finish_spec [src.Fresh] (site : Site) (h : s.log.Valid)
    (ready : Ready src s t depth ctx head items first) :
    finish src t site head ⦃ next u => Goal src s depth site ctx first
      (Full.angleClose site.site src.spec ctx head.start.val items) next u ⦄ := by
  simp only [finish, Full.angleClose, close_goal_eq, Std.bind_ok, ready.cursor]
  apply WP.spec_bind (reader.scan_doc_spec src head.items.span.stop (closeGoal site) t.mode)
  intro item hs
  rw [specGoal_eq, ← ready.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [ready.saved, specScan]
    exact rejected_lexical site e h ready.ext
  | Ok right =>
    have bounds := (reader.scan_valid (t := specToken right) hs.symm).1.1.bounds
    simp only [specScan, kind_ne, Std.bind_ok, ready.saved,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .Greater = .greater by rfl]
    by_cases hr : specTokenKind right.kind = .greater
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte]
      cases site with
      | Expression =>
        simp only [Std.bind_ok, Site.site, Full.AngleSite.missing, Bool.false_eq_true, ↓reduceIte,
          rejected]
        apply rejected_miss h ready.ext
        rfl
      | «Type» =>
        have probe : head.context.type_probe = ctx.flags.typeProbe := by rw [ready.context]; rfl
        simp only [probe, Site.site, Full.AngleSite.missing, Std.bind_ok, ↓reduceIte]
        by_cases hp : ctx.flags.typeProbe = true
        case neg =>
          simp only [hp]
          exact rejected_syntax .«Type» right.span.start h ready.ext
        simp only [hp, ↓reduceIte, WP.spec_ok]
        apply Delivers.done
        refine ⟨ready.ext, _, _, _, rfl, ⟨_, _, rfl,
          ⟨rfl, rfl, ready.valid.lo, Nat.le_refl _, ready.valid.rel.bounds.2, ready.valid.rel⟩⟩, ?_⟩
        simp [ready.tokens]
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    cases site with
    | «Type» =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Goal, Site.site,
        Full.AngleSite.resolve, id_eq, Initial.prependReply]
      apply committed ready right bounds
      simp
    | Expression =>
      have allow : head.context.allow_in = ctx.flags.allowIn := by rw [ready.context]; rfl
      simp only [allow, allowed_eq src t.mode ctx right.span.stop ready.mode, Std.bind_ok, ↓reduceIte,
        Goal, Site.site, Full.AngleSite.resolve, Initial.prependReply, resolve_follow,
        show (specToken right).span.stop = right.span.stop.val by rfl]
      cases followLabel src.spec ctx right.span.stop.val with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rejected, Std.bind_ok]
        apply rejected_miss h ready.ext
        rfl
      | some label =>
        apply committed ready right bounds
        rw [Initial.Derivation.observed_suffix _ .type_arguments_in_expression label _ _
          (by decide) (by decide)]
        simp

end seedbed_typescript.parser.driver.angle
