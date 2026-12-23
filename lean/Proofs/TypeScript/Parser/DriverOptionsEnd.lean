import Proofs.TypeScript.Parser.DriverImportToken
import Spec.TypeScript.Full.ImportOptionsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_options

open Spec.TypeScript

abbrev optionsPost (src : Slice U8) := relatedPost (dispatch.AtValue (specSource src))

private theorem close_spec (src : Slice U8) (s t : full.Parser) (ctx : Initial.Context)
    (value : full.Parsed) (v : Full.Node) (pos : Usize) (first : Initial.Derivation)
    {depth : Nat} (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t value v value.span.stop.val)
    (hi : pos.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    close src t ctx.flags.typeProbe value pos ⦃ next u => Delivers src depth (optionsPost src s
      (Initial.prependReply first (Initial.bindReply
        (Full.typeCloseReply (specSource src) ctx pos.val .rightBrace)
        (fun _ stop => .hit v stop {})))) next u ⦄ := by
  unfold close
  apply WP.spec_bind (type_close.read_spec src t pos .RightBrace ctx hm ext.2.1 hi)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightBrace = .rightBrace by rfl] at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨_, _, last, hit, ⟨_, rfl, _⟩, seen⟩ := post
    rw [hit]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, _, _, _, rfl, ⟨value, stop, rfl, rfl, rel.grow more⟩, ?_⟩
    simp [seen, ht, Initial.Derivation.append]

private theorem trailing_spec (src : Slice U8) (s t : full.Parser) (ctx : Initial.Context)
    (value : full.Parsed) (v : Full.Node) (first : Initial.Derivation)
    {depth : Nat} (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t value v value.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    trailing src t ctx.flags.typeProbe value ⦃ next u => Delivers src depth (optionsPost src s
      (Initial.prependReply first (Full.importOptionsEnd (specSource src) ctx v
        value.span.stop.val))) next u ⦄ := by
  unfold trailing Full.importOptionsEnd
  apply WP.spec_bind (import_token.take_spec src t value.span.stop .Comma .Token ctx hm
    ext.2.1 True.intro)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .Comma = .comma by rfl] at post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err e =>
    cases e
    case Miss =>
      have hi := rel.2.2.bounds.2
      rw [rel.2.1] at hi
      rw [post.2, Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
      exact close_spec src s u ctx value v value.span.stop (first.append {}) mode grow
        (rel.grow more) hi (by simp [post.1, ht, Initial.Derivation.append])
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, tr, hit, ⟨_, rfl, _, _, hi⟩, seen⟩ := post
    rw [hit, Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
    exact close_spec src s u ctx value v span.stop (first.append tr) mode grow
      (rel.grow more) hi (by simp [seen, ht, Initial.Derivation.append])

theorem finish_spec (src : Slice U8) (s t u : full.Parser) (ctx : Initial.Context)
    (pos : Usize) (first : Initial.Derivation) (a : Initial.Reply Full.Node) (r : Reply)
    {depth : Nat} (hm : ctx.mode = specMode t.mode) (h : s.log.Valid) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hp : dispatch.StagePost (NodeValue (specSource src)) t r u a) :
    finish src u s.log.live (pos, ctx.flags.typeProbe) r ⦃ next out => Delivers src depth
      (optionsPost src s (Initial.prependReply first
        (Full.importOptionsAfter (specSource src) ctx pos.val a))) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [finish, pending]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [finish, failed, Std.bind_ok] <;> erw [WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, rfl, ⟨value, rfl, rfl, span, means⟩, seen⟩ := post
    rw [finish, Full.importOptionsAfter, Full.import_cut_hit, Full.import_bind_hit,
      Full.prependReply_append]
    exact trailing_spec src s u ctx value v (first.append tr)
      (hm.trans (congrArg specMode more.1.symm)) grow ⟨rfl, span, means⟩
      (by simp [seen, ht, Initial.Derivation.append])

end seedbed_typescript.parser.driver.import_options
