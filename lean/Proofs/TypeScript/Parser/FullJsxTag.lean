import Proofs.TypeScript.Parser.FullJsxMember
import Proofs.TypeScript.Parser.FullJsxBase
import Proofs.TypeScript.Parser.FullTag
import Spec.TypeScript.Full.JsxTagRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

private abbrev NodeResult := core.result.Result full.Parsed error.ParseError × full.Parser

private theorem node_choice {src : Source} {s : full.Parser} {first rest : Initial.Reply Full.Node}
    {m : Result NodeResult} {k : NodeResult → Result NodeResult}
    (hm : m ⦃ r t => full.NodePost src s r t first ⦄)
    (keep : ∀ r t, r ≠ .Err .Miss → k (r, t) = ok (r, t))
    (miss : ∀ t : full.Parser, t.mode = s.mode → t.log.Valid →
      k (.Err .Miss, t) ⦃ r out => full.NodePost src t r out rest ⦄) :
    Std.bind m k ⦃ r out => full.NodePost src s r out (Initial.choiceReply first rest) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨ext, post⟩
  by_cases he : r = .Err .Miss
  · subst r
    rw [post.2, Initial.choiceReply]
    apply WP.spec_mono (miss t ext.1 ext.2.1)
    rintro ⟨_, _⟩ retryPost
    exact full.Post.retry ext post.1 retryPost
  · rw [keep r t he, WP.spec_ok]
    refine ⟨ext, ?_⟩
    cases r with
    | Ok p =>
      obtain ⟨v, stop, tr, rfl, rel, tokens⟩ := post
      exact ⟨v, stop, tr, rfl, rel, tokens⟩
    | Err e =>
      cases e
      case Miss => contradiction
      case TooLarge => exact post
      all_goals rw [post]; rfl

theorem parse_jsx_tag_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_tag_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_tag_name ctx q.pos.val) ⦄ := by
  unfold parse_jsx_tag_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨mode, log, nodes⟩ := s
    cases mode
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
      simp [hd, Full.run_jsx_tag_name, Full.jsxTagNameReply, hm, specMode]
      exact ⟨.refl h, rfl, rfl⟩
    let s : full.Parser := ⟨.Tsx, log, nodes⟩
    simp
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.run_jsx_tag_name, Full.jsxTagNameReply,
      ite_eq_left (show ctx.mode = .tsx from hm)]
    apply node_choice (full.Post.tagged
      (jsx_word.parse_jsx_namespaced_name_spec src s { q with depth := d } ctx hm hc h h32))
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t ht vt
    have mode : ctx.mode = specMode t.mode := by rw [ht, hm]
    apply node_choice (full.Post.tagged
      (parse_jsx_member_name_spec src t { q with depth := d } ctx mode hc vt h32))
    · intro r u hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro u hu vu
    exact tag_base_spec src u q ctx (by rw [hu, mode]) hc vu h32

end seedbed_typescript.parser.jsx_member
