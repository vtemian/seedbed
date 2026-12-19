import Proofs.TypeScript.Parser.Build
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem NodeRel.bounds {src : Source} {s : Parser} {p : Parsed} {v : Node}
    (h : NodeRel src s p v) :
    p.span.start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ src.length := by
  obtain ⟨_, _, hd⟩ := h.2.lookup
  have hb := (decodeNode_span hd).2
  rw [h.1] at hb
  exact hb

theorem Post.weaken {A B : Type} {last : A → Nat} {rel : Parser → A → B → Prop}
    {s t : Parser} {r : Outcome A} {ans : Reply B} (h : Post true last rel s r t ans) :
    Post false last rel s r t ans := by
  cases r with
  | Ok => exact h
  | Err e =>
    cases e
    case Miss =>
      obtain ⟨hm, hv, ha, hl, _, he⟩ := h
      exact ⟨hm, hv, ha, hl, by simp, he⟩
    all_goals exact h

theorem Parser.parser_node_body (src : Source) (s : Parser) (span : text.Span) (kind : tree.NodeKind)
    (v : Initial.Node) (h32 : U32.max < Usize.max) (hv : s.log.Valid)
    (hd : decodeNode src (decode src s.arena.nodes.val) ⟨span, kind⟩ = some v) :
    s.node span kind ⦃ r out => NodeBodyPost src s r out (.hit v span.stop.val {}) ⦄ := by
  apply WP.spec_mono (parser_node_hit src s s span kind v {} h32 rfl hv (by simp) (by simp)
    (by simp) hd)
  rintro ⟨_, _⟩ hp
  apply Post.weaken
  exact hp

theorem Parser.parser_child {A B : Type} {c : Bool} {last : A → Nat} {rel : Parser → A → B → Prop}
    {k : Outcome Parsed × Parser → Computation A} {ans : Reply B}
    (src : Source) (s : Parser) (span : text.Span) (kind : tree.NodeKind) (v : Initial.Node)
    (h32 : U32.max < Usize.max) (hv : s.log.Valid)
    (hd : decodeNode src (decode src s.arena.nodes.val) ⟨span, kind⟩ = some v)
    (hlarge : k (.Err .TooLarge, s) = ok (.Err .TooLarge, s))
    (hok : ∀ id t, t.mode = s.mode → t.log.Valid →
      s.arena.nodes.val <+: t.arena.nodes.val → Means src t.arena id v →
      k (.Ok ⟨id, span⟩, t) ⦃ r out => Post c last rel t r out ans ⦄) :
    Std.bind (s.node span kind) k ⦃ r out => Post c last rel s r out ans ⦄ := by
  apply WP.spec_bind (parser_node_spec _ _ _ h32)
  rintro ⟨r, t⟩ (⟨rfl, rfl, hb⟩ | ⟨id, rfl, hi, _, hm, ht, hn⟩)
  · rw [hlarge, WP.spec_ok]
    exact ⟨rfl, hv, by simp, by simp, Or.inl hb⟩
  · have ha : s.arena.nodes.val <+: t.arena.nodes.val := by rw [hn]; simp
    have hv' : Means src t.arena id v := by rw [Means, hn, resolve_push src _ hi]; exact hd
    apply WP.spec_mono (hok id t hm (ht ▸ hv) ha hv')
    rintro ⟨r, out⟩ ⟨hm', vo, ha', hl, hr⟩
    rw [ht] at hl hr
    exact ⟨hm'.trans hm, vo, ha.trans ha', hl, hr⟩

end seedbed_typescript.parser
