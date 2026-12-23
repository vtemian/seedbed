import Proofs.TypeScript.Parser.DriverGroupsResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {head : Head} {post : Post} {a : full.Items} {xs : List Full.Node} {tr : Initial.Derivation}

theorem last_spec (ready : Setup src s q ctx head post) (ext : full.Extends s t)
    (ht : recorded s t tr) (chunk : Chunk (specSource src) t a q.pos.val xs)
    (eq : read src q ctx = Initial.prependReply tr
      (Full.groupLast q.pos.val a.span.stop.val xs
        (Initial.run Full.grammar (specSource src) q.depth.val .modifier_list
          (ctx.enter .parameterModifiers) a.span.stop.val))) :
    last src t head a ⦃ next u => Delivers src (q.depth.val + 1) post next u ⦄ := by
  simp only [last, ready.at_eq, Std.bind_ok]
  apply WP.spec_bind (parse_words ready ext _)
  rintro ⟨r, u⟩ ⟨more, reply⟩
  have grow := ext.trans more
  have left := chunk.grow more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [reply.2] at eq
      exact finish_chunk ready grow (tr := tr) (by unfold recorded; rw [reply.1]; exact ht) left eq
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      refine ready.onError grow (by intro bad; cases bad) ?_
    case TooLarge => exact reply
    all_goals rw [eq, reply]; rfl
  | Ok b =>
    obtain ⟨v, _, rest, hit, ⟨rfl, resolves⟩, tokens⟩ := reply
    have right : full.ItemsRel (specSource src) u b v b.span.stop.val := ⟨rfl, resolves⟩
    have room := (keyword_bounds hit right).2
    rw [hit] at eq
    apply WP.spec_bind (left.join right room)
    rintro out ⟨cursor, combined⟩
    apply ready.onHit grow (recorded_append (rest := rest) ht tokens) combined.rel
    rw [cursor]
    exact eq

theorem Chunk.ofRest {v : Initial.Items Full.Node} {start : Nat}
    (rel : modifier_list.ModifierRel (specSource src) start t a v a.span.stop.val) :
    Chunk (specSource src) t a start v.values := by
  obtain ⟨items, lo, plain, len, ids⟩ := rel
  constructor
  · rw [← lo]
    have full := ids.toItems (items := a) items.bounds.1 items.bounds.2
    rw [plain] at full
    exact full
  · rw [← items.length]
    exact len

end seedbed_typescript.parser.driver.groups
