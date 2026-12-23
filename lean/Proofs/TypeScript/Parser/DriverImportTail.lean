import Proofs.TypeScript.Parser.DriverImportArguments
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverQueryName
import Proofs.TypeScript.Parser.FullProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_tail

open Spec.TypeScript

private theorem cut_hit {a : Initial.Reply Full.Node} {pos stop : Nat} {n : Full.Node}
    {tr : Initial.Derivation} (hit : Initial.cutReply pos a = .hit n stop tr) :
    a = .hit n stop tr := by
  cases a with
  | hit => exact hit
  | fail why => cases why <;> cases hit

private theorem cut_noMiss {a : Initial.Reply Full.Node} {pos : Nat} :
    Initial.cutReply pos a ≠ .fail .miss := by
  cases a with
  | hit => simp [Initial.cutReply]
  | fail why => cases why <;> simp [Initial.cutReply]

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {arg : Full.Node} {attrs : Option Full.Node} {first : Initial.Derivation}

theorem Ready.advance (h : Ready src s t head ctx arg attrs first) (u : full.Parser)
    (pos : Usize) (last : Initial.Derivation) (more : full.Extends t u)
    (lo : head.q.pos.val ≤ pos.val) (hi : pos.val ≤ (specSource src).length)
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ last.tokens) :
    Ready src s u { head with q := { head.q with pos } } ctx arg attrs (first.append last) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.wide, h.children,
    h.saved, h.ext.trans more, ⟨h.bounds.1.trans lo, hi⟩, h.argument.grow more.2.2.1,
    arrow.optional_grow (t := u) h.attributes more.2.2.1,
    by simp [seen, h.tokens, Initial.Derivation.append]⟩

theorem Ready.start_spec (h : Ready src s t head ctx arg attrs first) :
    start src t head ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.importTypeTailReply (specSource src) ctx
        (Initial.run (Full.incremental Full.driverRules) (specSource src) head.q.depth.val)
        head.start.val arg attrs head.q.pos.val))) next out ⦄ := by
  unfold start Full.importTypeTailReply Full.importQualifierReply
  apply WP.spec_bind (import_token.take_spec src t head.q.pos .Dot .Token ctx h.mode
    h.ext.2.1 True.intro)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  have mode := h.mode.trans (congrArg specMode more.1.symm)
  simp only [import_token.Mode.read, show specTokenKind .Dot = .dot by rfl] at post
  cases r with
  | Err e =>
    cases e
    case Miss =>
      have next := h.advance u head.q.pos {} more (Nat.le_refl _) h.bounds.2 (by simp [post.1])
      rw [post.2, Initial.bindReply, Initial.markReply, Initial.optReply,
        Full.import_bind_hit, Full.prependReply_append]
      exact next.arguments_spec (id := none) (qualifierNode := none) rfl
    all_goals
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok dot =>
    obtain ⟨_, _, middle, hit, ⟨_, rfl, _, lo, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, Full.requiredPropertyReply, Full.incremental_entity_name]
    unfold qualifier
    apply WP.spec_bind (scanner.scan_correct src dot.stop .Normal u.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨grow, rfl⟩
    | Ok x =>
      simp only [specScan, keyword_head.property_or_eof_eq, Std.bind_ok]
      cases Full.propertyWord (specToken x) || (specToken x).kind == .eof with
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨grow, rfl⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (type_query.required_spec src u { head.q with pos := dot.stop }
          ctx mode h.context grow.2.1 h.wide)
        rintro ⟨r, v⟩ ⟨extra, post⟩
        have advanced := more.trans extra
        cases r with
        | Err e =>
          simp only [failed, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          refine ⟨h.ext.trans advanced, ?_⟩
          cases e
          case Miss => exact False.elim (cut_noMiss post.2)
          case TooLarge => exact post
          all_goals rw [post]; rfl
        | Ok pair =>
          obtain ⟨parsed, stop⟩ := pair
          obtain ⟨n, _, tr, entry, ⟨rfl, _, _, means⟩, tokens⟩ := post
          have progress := Initial.Ranks.run_progress Full.grammar_checked (r := .entity_name)
            rfl hi (cut_hit entry)
          rw [entry, Initial.prependReply, Initial.markReply, Initial.optReply,
            Full.import_bind_hit, Full.prependReply_append]
          let last := { middle.append tr with marks :=
            ⟨.import_type_body, "qualifier", head.q.pos.val, stop.val⟩ :: (middle.append tr).marks }
          have next := h.advance v stop last advanced (lo.trans progress.1.le) progress.2
            (by simp [tokens, seen, last, Initial.Derivation.append])
          apply next.arguments_spec (id := some parsed.id) (qualifierNode := some n)
          unfold full.Means at means
          rw [full.resolveOptional, means]
          rfl

end seedbed_typescript.parser.driver.import_tail
