import Proofs.TypeScript.Parser.Build
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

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

end seedbed_typescript.parser
