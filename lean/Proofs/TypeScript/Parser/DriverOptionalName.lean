import Proofs.TypeScript.Parser.DriverOptionalPlan
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullProperty
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.optional.Plan

open Spec.TypeScript

private theorem property_private {src : Full.Read.Input} {pos d stop : Nat} {ctx : Initial.Context}
    {x : Token} {n : Full.Node} {tr : Initial.Derivation}
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok x)
    (hit : Full.Read.run Full.grammar src d .property_access ctx pos = .hit n stop tr) :
    n.kind = .privateIdentifier ↔ x.kind = .privateIdentifier := by
  cases d with
  | zero => cases hit
  | succ d =>
    simp only [Full.Read.run_property_access, Full.Read.propertyAccessReply, hs] at hit
    split at hit
    · contradiction
    split at hit
    next =>
      unfold Full.Read.propertyLook at hit
      have hh : Full.propertyHit ctx pos x = .hit n stop tr := by
        split at hit
        · split at hit
          · contradiction
          · split at hit
            · contradiction
            · exact hit
        · exact hit
      unfold Full.propertyHit at hh
      split at hh <;> cases hh <;> simp_all [Full.Node.inContext, Full.Node.kind]
    next => contradiction

variable {p : Plan} {t : full.Parser} {post : Post}

private theorem property_run (p : Plan) (pos : Usize) :
    p.read .property_access p.ctx pos.val =
      Full.Read.run Full.grammar p.source p.q.depth.val .property_access p.ctx pos.val := by
  rw [read, Full.Read.incremental_available rfl]

private theorem private_branch {α : Type} (priv : Prop) [Decidable priv] (typed : Bool) (bad good : α) :
    (if priv then if typed then bad else good else good) =
      if priv ∧ typed then bad else good := by
  by_cases h : priv <;> simp [h]

theorem name_spec (p : Plan) (pos : Usize) (first : Bool)
    (ext : full.Extends p.s t) (tr : Initial.Derivation)
    (tokens : trace.view t.log.entries = trace.view p.s.log.entries ++ tr.observed)
    (go : p.Handles (Initial.markReply p.site.rule "property" p.pos (Initial.prependReply tr
      (Full.optionalName p.source p.ctx p.read pos.val first))) post) :
    «name» p.src t p.work pos first ⦃ next u => p.send post next u ⦄ := by
  unfold «name»
  apply WP.spec_bind (reader.scan_doc_spec p.src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← p.mode_at ext] at hs
  change specScan item = Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes pos.val .normal at hs
  rw [Full.optionalName, ← hs] at go
  cases item with
  | Err err =>
    simp only [driver.failed, Std.bind_ok, WP.spec_ok]
    exact go.failed ext (by intro bad; cases bad) rfl
  | Ok x =>
    let allowed := if first then Full.propertyWord (specToken x)
      else Full.propertyWord (specToken x) || (specToken x).kind == .eof
    have allowEq :
        (if first then named.property_word x.kind else keyword_head.property_or_eof x.kind) =
          ok allowed := by
      cases first <;> simp [allowed, named.property_word_eq, keyword_head.property_or_eof_eq]
    simp only [allowEq, Std.bind_ok]
    by_cases okName : allowed = true
    case neg =>
      simp only [ite_eq_right okName, driver.failed, Std.bind_ok, WP.spec_ok]
      unfold allowed at okName
      simp only [specScan, ite_eq_right okName] at go
      exact go.failed ext (by intro bad; cases bad) rfl
    simp only [ite_eq_left okName]
    unfold allowed at okName
    simp only [specScan, ite_eq_left okName, p.property_run pos] at go
    apply WP.spec_bind (named.read_property_access_spec p.src t (p.child pos) p.ctx
      (p.mode_at ext) p.context ext.2.1 p.wide)
    rintro ⟨r, u⟩ ⟨more, result⟩
    have grow := ext.trans more
    cases r with
    | Err e =>
      cases e <;> simp only [driver.failed, Std.bind_ok] <;> erw [WP.spec_ok]
      case TooLarge => exact go.failed grow (by intro bad; cases bad) result
      case Miss =>
        rw [result.2] at go
        exact go.failed grow (by intro bad; cases bad) rfl
      all_goals
        rw [result] at go
        exact go.failed grow (by intro bad; cases bad) rfl
    | Ok item =>
      obtain ⟨n, _, last, hit, ⟨rfl, _, means⟩, seen⟩ := result
      have privEq := property_private (src := p.source) (x := specToken x) hs.symm hit
      have typed : core.option.Option.is_none p.src.javascript = p.source.language.typed :=
        p.src.typed_eq.symm
      simp only [hit, Initial.cutReply, privEq] at go
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, typed,
        show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      simp only [private_branch]
      by_cases reject : (specToken x).kind = .privateIdentifier ∧ p.source.language.typed = true
      · simp only [ite_eq_left reject, driver.failed, Std.bind_ok]
        erw [WP.spec_ok]
        simp only [ite_eq_left reject] at go
        exact go.failed grow (by intro bad; cases bad) rfl
      simp only [ite_eq_right reject, Initial.prependReply, Initial.markReply] at go
      simp only [ite_eq_right reject]
      refine go.hit grow ?_ ?_ rfl
      · exact Option.map_eq_some_iff.mpr ⟨_, means, rfl⟩
      · cases p.site <;> simp [seen, tokens, Full.OptionalSite.rule, Initial.Derivation.append]

end seedbed_typescript.parser.driver.optional.Plan
