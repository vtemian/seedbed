import Proofs.TypeScript.Parser.FullJsxMember
import Proofs.TypeScript.Parser.FullJsxBase
import Proofs.TypeScript.Parser.FullTag
import Spec.TypeScript.Full.ReadJsxTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

theorem read_jsx_tag_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsx_tag_name src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsx_tag_name ctx q.pos.val) ⦄ := by
  unfold read_jsx_tag_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨mode, log, nodes⟩ := s
    cases mode
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
      simp [hd, Full.Read.run_jsx_tag_name, Full.Read.jsxTagNameReply, hm, specMode]
      exact ⟨.refl h, rfl, rfl⟩
    let s : full.Parser := ⟨.Tsx, log, nodes⟩
    simp
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.Read.run_jsx_tag_name, Full.Read.jsxTagNameReply,
      ite_eq_left (show ctx.mode = .tsx from hm)]
    apply full.Post.choice (full.Post.tagged
      (jsx_word.read_jsx_namespaced_name_spec src s { q with depth := d } ctx hm hc h h32))
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t ht vt
    have mode : ctx.mode = specMode t.mode := by rw [ht, hm]
    apply full.Post.choice (full.Post.tagged
      (read_jsx_member_name_spec src t { q with depth := d } ctx mode hc vt h32))
    · intro r u hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro u hu vu
    exact tag_base_spec src u q ctx (by rw [hu, mode]) hc vu h32

theorem parse_jsx_tag_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_tag_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_tag_name ctx q.pos.val) ⦄ := by
  rw [parse_jsx_tag_name]
  simpa only [reader.Input.run_plain] using
    read_jsx_tag_name_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.jsx_member
