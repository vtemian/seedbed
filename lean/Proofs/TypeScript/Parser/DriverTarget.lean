import Proofs.TypeScript.Parser.DriverLoop
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem missing_target {src : Source} {s t : full.Parser} (ctx : Initial.Context)
    (pos : Nat) (equal : token.Token) (q : Usize) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries ++ [trace.blank equal])
    (hi : q.val ≤ src.length) :
    full.Parser.push t ⟨⟨q, q⟩, full.project ctx, .Identifier⟩ ⦃ r out =>
      full.NodePost src s r out (Full.initializerFinish pos (specToken equal)
        (.hit (Full.Node.inContext ctx ⟨q.val, q.val⟩ .identifier (.derived .nil)) q.val {})) ⦄ := by
  refine full.push_node_spec (tr := ⟨[specToken equal], [⟨.initializer, "equal", pos, q.val⟩]⟩)
    ext h32 ?_ rfl ?_
  · rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) hi)]
    rfl
  · simp [ht]

theorem initializer_target_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (child : full.Request)
    (ctx : Initial.Context) (pos : Nat) (equal : token.Token) (a : Initial.Reply Full.Node)
    (hm : ctx.mode = specMode t.mode) (hc : child.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank equal]) (hi : child.pos.val ≤ src.spec.bytes.length)
    (takeChild : Delivers src (child.depth.val + 1)
      (fun r out => dispatch.StagePost (dispatch.CursorValue src.spec pos) s r out
        (Full.initializerFinish pos (specToken equal) a))
      (.Call (.Node .AssignmentExpression) child (.InitializerValue s.log.live child.pos)) t) :
    initializer_target src t child s.log.live ⦃ next u => Delivers src (child.depth.val + 1)
      (fun r out => dispatch.StagePost (dispatch.CursorValue src.spec pos) s r out
        (Full.initializerFinish pos (specToken equal)
          (Full.initializerTargetReply src.spec ctx child.pos.val a))) next u ⦄ := by
  have probe : child.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  unfold initializer_target Full.initializerTargetReply
  rw [probe]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact takeChild
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src child.pos .Normal t.mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    | Ok x =>
      simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
      conv =>
        lhs
        arg 1
        equals ok (decide (specTokenKind x.kind ∈
          [TokenKind.comma, .rightParen, .rightBracket, .rightBrace])) => cases x.kind <;> rfl
      simp only [Std.bind_ok, decide_eq_true_eq]
      by_cases boundary : specTokenKind x.kind ∈
          [TokenKind.comma, .rightParen, .rightBracket, .rightBrace]
      case neg =>
        simp only [ite_eq_right boundary, WP.spec_ok]
        exact takeChild
      simp only [ite_eq_left boundary, hc]
      apply WP.spec_bind (missing_target ctx pos equal child.pos h32 ext ht hi)
      rintro ⟨r, out⟩ ⟨grow, post⟩
      cases r with
      | Err e =>
        simp [failed]
        apply Delivers.done
        exact ⟨grow, post⟩
      | Ok p =>
        simp
        apply Delivers.done
        obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
        exact ⟨grow, v, stop, tr, hit, Or.inl ⟨p, rfl, rel⟩, tokens⟩

end seedbed_typescript.parser.driver
