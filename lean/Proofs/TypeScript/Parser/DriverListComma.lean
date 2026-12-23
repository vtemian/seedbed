import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.FullNamedEntry
import Spec.TypeScript.Full.CommaAfterRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.list

open Spec.TypeScript

def CommaRel (src : Source) (head : Head) (out : full.Parser) (next : Head)
    (xs : Initial.Items Full.Node) (stop : Nat) : Prop :=
  next.saved = head.saved ∧ next.start = head.start ∧ next.depth = head.depth ∧
  next.context = head.context ∧ next.items.trailing_comma = xs.trailingComma ∧
  xs.span.stop = stop ∧ next.Valid src out xs

theorem comma_at_spec (src : Slice U8) (s : full.Parser) (head : Head) (item : full.Parsed)
    (cursor : Usize) (ctx : Initial.Context) {items : Initial.Items Full.Node} {v : Full.Node}
    (hm : ctx.mode = specMode s.mode) (h : s.log.Valid)
    (valid : head.Valid (specSource src) s items)
    (rel : full.NodeRel (specSource src) s item v item.span.stop.val)
    (lt : head.items.span.stop.val < cursor.val) (hi : cursor.val ≤ (specSource src).length) :
    comma_at src s head item cursor ⦃ r out => full.Post (CommaRel (specSource src) head) s r out
      (Full.commaAfterReply (specSource src) ctx items v cursor.val) ⦄ := by
  unfold comma_at Full.commaAfterReply
  step with named_list.named_comma_spec src s cursor ctx hm h as ⟨r, t, hp⟩
  obtain ⟨ext, post⟩ := hp
  have kept := valid.grow ext
  have means := (rel.grow ext).2.2
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      apply WP.spec_bind (append_spec src t head item cursor false kept means lt hi)
      rintro next ⟨saved, start, depth, context, flag, ok⟩
      rw [WP.spec_ok]
      exact ⟨ext, _, _, _, rfl, ⟨saved, start, depth, context, flag, rfl, ok⟩, by simp [post.1]⟩
    all_goals simp only [WP.spec_ok]
    case TooLarge => exact ⟨ext, post⟩
    all_goals exact ⟨ext, by rw [post]; rfl⟩
  | Ok stop =>
    obtain ⟨_, _, first, hit, ⟨rfl, rfl⟩, tokens⟩ := post
    have progress := (Full.namedCommaReply_progress hit).2
    rw [hit]
    apply WP.spec_bind (append_spec src t head item stop true kept means
      (lt.trans progress.1) progress.2)
    rintro next ⟨saved, start, depth, context, flag, ok⟩
    rw [WP.spec_ok]
    exact ⟨ext, _, _, _, rfl, ⟨saved, start, depth, context, flag, rfl, ok⟩, tokens⟩

theorem comma_spec (src : Slice U8) (s : full.Parser) (head : Head) (item : full.Parsed)
    (ctx : Initial.Context) {items : Initial.Items Full.Node} {v : Full.Node}
    (hm : ctx.mode = specMode s.mode) (h : s.log.Valid)
    (valid : head.Valid (specSource src) s items)
    (rel : full.NodeRel (specSource src) s item v item.span.stop.val)
    (lt : head.items.span.stop.val < item.span.stop.val) :
    comma src s head item ⦃ r out => full.Post (CommaRel (specSource src) head) s r out
      (Full.commaAfterReply (specSource src) ctx items v item.span.stop.val) ⦄ := by
  have hi := rel.2.2.bounds.2
  rw [rel.2.1] at hi
  exact comma_at_spec src s head item item.span.stop ctx hm h valid rel lt hi

end seedbed_typescript.parser.driver.list
