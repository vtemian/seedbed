import Proofs.TypeScript.Parser.DriverSeriesLevel
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

private def kind (level : Level) (items : full.Items) : full.Kind :=
  match level with
  | .Intersection => .IntersectionType items
  | .Union => .UnionType items

private theorem wrap_spec (src : Source) (s : full.Parser) (level : Level) (xs : list.Head)
    (ctx : Initial.Context) (left stop : Usize) (start : Nat) (values : List Full.Node)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (hc : xs.context = full.project ctx)
    (lo : left.val ≤ stop.val) (hi : stop.val ≤ src.length)
    (valid : xs.Valid src s ⟨⟨start, stop.val⟩, values, false⟩) :
    wrap s level xs ⟨left, stop⟩ ⦃ next u =>
      Published src s (level.spec.wrap ctx start ⟨left.val, stop.val⟩ values) stop.val next u ⦄ := by
  let node : full.Node := ⟨⟨left, stop⟩, xs.context, kind level xs.items⟩
  let value := level.spec.wrap ctx start ⟨left.val, stop.val⟩ values
  have hd : full.decodeNode src (full.decode src s.nodes.val) node = some value := by
    rw [full.decodeNode, ite_eq_left (And.intro lo hi)]
    cases level <;> simp only [node, kind, hc, valid.rel.2] <;> rfl
  have hs : value.span = specSpan node.span := by cases level <;> rfl
  have proof := publish_spec h wide hd hs
  cases level <;> simp only [wrap, Std.bind_ok] <;> exact proof

theorem finish_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (depth start : Nat) (prior : List Full.Node) (item : full.Parsed) (v : Full.Node)
    (first : Initial.Derivation) (wide : U32.max < Usize.max)
    (hc : head.list.context = full.project ctx) (ext : full.Extends s t)
    (valid : head.list.Valid (specSource src) t
      ⟨⟨start, head.list.items.span.stop.val⟩, prior, false⟩)
    (lo : ∀ a, head.start = some a → a.val ≤ item.span.stop.val)
    (rel : full.NodeRel (specSource src) t item v item.span.stop.val)
    (lt : head.list.items.span.stop.val < item.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish t head item ⦃ next u => Goal src s depth (Initial.prependReply first
      (.hit (head.level.spec.complete ctx start (head.start.map (·.val)) prior v item.span.stop.val)
        item.span.stop.val {})) next u ⦄ := by
  have hi := rel.2.2.bounds.2
  rw [rel.2.1] at hi
  cases anchor : head.start with
  | none =>
    simp only [finish, anchor, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, v, _, first.append {}, rfl, ⟨item, rfl, rel⟩, ?_⟩
    simp [ht, Initial.Derivation.append]
  | some left =>
    simp only [finish, anchor]
    step with list.append_spec src t head.list item item.span.stop false valid rel.2.2 lt hi
      as ⟨xs, _, _, _, context, _, ok⟩
    apply WP.spec_mono (wrap_spec (specSource src) t head.level xs ctx left item.span.stop
      start (prior ++ [v]) ext.2.1 wide (context.trans hc) (lo left anchor) hi ok)
    rintro ⟨next, u⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
    · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
    apply Delivers.done
    refine ⟨ext.trans grow, _, _, first.append {}, rfl, ⟨p, rfl, built⟩, ?_⟩
    simp [same, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.type_series
