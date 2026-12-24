import Proofs.TypeScript.Parser.EscapeBytes
import Proofs.TypeScript.Parser.TokenEq
import Proofs.TypeScript.Tree.Walk
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.keyword

open Spec.TypeScript Spec.TypeScript.Initial tree.walk

private theorem keyword_width_spec {src : Source} {t : Table} {k : tree.NodeKind}
    {shape : Shape Initial.Node} (hk : decodeKind src t k = some shape) :
    keyword_width k ⦃ r => r.val = shape.keywordWidth ⦄ := by
  cases k <;> simp [decodeKind, Option.bind_eq_some_iff] at hk
  all_goals repeat obtain ⟨_, _, hk⟩ := hk
  case VariableDeclarationList =>
    have hc : specTokenKind .KwConst = .kwConst := rfl
    simp only [keyword_width, kind_eq, hc, Std.bind_ok, decide_eq_true_eq]
    split
    next he =>
      simp [he, Shape.keywordWidth, Shape.syntaxKeyword]
      decide +kernel
    next he =>
      rw [WP.spec_ok]
      unfold Shape.keywordWidth Shape.syntaxKeyword
      split
      next h => exact (he (Shape.variableDeclarationList.inj h).1).elim
      · contradiction
      · contradiction
      · rfl
  all_goals simp [keyword_width, Shape.keywordWidth, Shape.syntaxKeyword]
  all_goals decide +kernel

private theorem keyword_escape_spec (src : Slice U8) {a : tree.Arena}
    {id : tree.NodeId} {v : Initial.Node} (h : Means (specSource src) a id v) :
    keyword_escape src a id ⦃ r => r.map (·.val) = keywordEscape (specSource src) v ⦄ := by
  obtain ⟨⟨span, kind⟩, hn, hd⟩ := h.lookup
  unfold keyword_escape
  step as ⟨o, ho⟩
  rw [ho, hn]
  unfold decodeNode at hd
  split at hd
  · obtain ⟨shape, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
    step with keyword_width_spec hk as ⟨width, hw⟩
    step with has_escape_spec src span.start width as ⟨b, hb⟩
    cases b <;> simp [keywordEscape, Node.span, Node.kind, specSpan, ← hw, ← hb]
  · contradiction

private theorem loop_spec (src : Slice U8) (a : tree.Arena) (w : Walk)
    (es : List Initial.Event) (hw : Walk.Ready (specSource src) a w es) :
    first_keyword_escape_loop a src w ⦃ r => r.map (·.val) =
      (es.filterMap Initial.Event.entered).findSome? (keywordEscape (specSource src)) ⦄ := by
  induction es generalizing w with
  | nil =>
    unfold first_keyword_escape_loop
    step with Walk.walk_next_spec hw as ⟨r, out, hs⟩
    obtain ⟨rfl, _⟩ := hs
    rw [WP.spec_ok]; rfl
  | cons e es ih =>
    unfold first_keyword_escape_loop
    step with Walk.walk_next_spec hw as ⟨r, out, hs⟩
    cases e with
    | leave n =>
      obtain ⟨j, rfl, _, ho⟩ := hs
      exact ih out ho
    | enter n =>
      obtain ⟨j, rfl, hm, ho⟩ := hs
      step with keyword_escape_spec src hm as ⟨candidate, hc⟩
      simp only [List.filterMap_cons, Initial.Event.entered, List.findSome?_cons, ← hc]
      cases candidate with
      | none => exact ih out ho
      | some => rw [WP.spec_ok]; rfl

theorem first_keyword_escape_spec (src : Slice U8) {a : tree.Arena}
    {id : tree.NodeId} {v : Initial.Node} (h : Means (specSource src) a id v) :
    first_keyword_escape src a id ⦃ r => r.map (·.val) = firstKeywordEscape (specSource src) v ⦄ := by
  unfold first_keyword_escape
  step with has_escape_spec src 0#usize src.len as ⟨b, hb⟩
  cases b with
  | true =>
    simp only [↓reduceIte]
    step with Walk.walk_from_root_spec h as ⟨w, hw⟩
    apply WP.spec_mono (loop_spec src a w v.events hw)
    intro r hr
    rw [Initial.Node.events_preorder] at hr
    exact hr
  | false =>
    have hl : src.len.val = (specSource src).length := by simp [specSource]
    have hn : 92 ∉ specSource src := by
      simpa [hl, hasEscape, List.contains_iff_mem] using hb.symm
    simp [firstKeywordEscape_plain v hn]

end seedbed_typescript.parser.keyword
