import Proofs.TypeScript.Parser.Attached
import Proofs.TypeScript.Parser.Build
import Proofs.TypeScript.Parser.Sequence
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

private theorem number_hit {src : Source} {s : Parser} {log : trace.Trace} {x : token.Token}
    {call : Call Value} {pos : Nat} (h32 : U32.max < Usize.max) (hv : log.Valid)
    (ht : log.tokens = s.log.tokens ++ [x])
    (he : eval (owner := .type) src call (.root (specMode s.mode)) pos (.tok .normal .kwNumber) =
      .hit (specToken x) x.span.stop.val { tokens := [specToken x] }) :
    Parser.node { s with log } x.span .NumberKeyword ⦃ r out => NodePost src s r out
      (.hit (.mk (specToken x).span .numberKeyword) x.span.stop.val
        ⟨[specToken x], [⟨.type, "number", pos, x.span.stop.val⟩]⟩) ⦄ := by
  have hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length := by
    rw [eval] at he
    split at he
    · contradiction
    next item hs =>
      split at he
      next hk =>
        have h := (scan_valid hs).1
        have hl : item.span.start < item.span.stop := by simpa [hk.2] using h.2.2
        have hh := h.1.bounds.2
        cases he
        exact ⟨hl.le, hh⟩
      · contradiction
  apply Parser.parser_node_hit src s { s with log } x.span .NumberKeyword _ _ h32 rfl hv (by simp)
  · dsimp
    rw [ht]
    exact List.prefix_append ..
  · simp [ht]
  · simp [decodeNode, hb, decodeKind, specToken]

theorem type_step (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : ∀ d : Usize, depth.val = d.val + 1 → ArgumentsSpec src d) : TypeSpec src depth := by
  intro s pos h
  unfold parse_type
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next hz =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show depth.val ≠ 0 by scalar_tac)
    rw [hn, run_type, enter_type_root, typeReply]
    unfold Parser.take
    let call := run grammar (specSource src) n
    step with terminal_spec src s.log pos s.mode ⟨.Normal, .KwNumber⟩ h .type call as ⟨pair, hp⟩
    rcases pair with ⟨r, log⟩
    obtain ⟨hv, hr⟩ := hp
    simp only [specGoal, specTokenKind] at hr
    cases r with
    | Ok span =>
      obtain ⟨x, rfl, ht, he⟩ := hr
      simp [he]
      exact number_hit h32 hv ht he
    | Err e =>
      cases e with
      | SyntaxError _ | Exhausted => exact False.elim hr
      | Lexical e =>
        obtain ⟨rfl, he⟩ := hr
        simp [he, NodePost, Post, h]
      | TooLarge =>
        obtain ⟨rfl, hl, _⟩ := hr
        simp [NodePost, Post, h, hl]
      | Miss =>
        obtain ⟨rfl, he⟩ := hr
        simp [he, referenceReply]
        step with Parser.parser_ident_as_spec s src pos .GenericType h h32 .type call as ⟨r, t, hi⟩
        simp only [specNameRole] at hi
        obtain ⟨hm, vt, ha, hl, hr⟩ := hi.toNode
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          apply Post.mark
          refine ⟨hm, vt, ha, hl, ?_⟩
          cases e with
          | Miss => exact ⟨hr.1, by rw [hr.2]; rfl⟩
          | TooLarge => exact hr
          | Lexical _ | SyntaxError _ | Exhausted => rw [hr]; rfl
        | Ok parsed =>
          obtain ⟨v, tr, he, ⟨hs, hname⟩, ht⟩ := hr
          obtain ⟨_, _, hd⟩ := hname.lookup
          have hb := (decodeNode_span hd).2
          rw [hs] at hb
          simp [core.result.Result.Insts.CoreOpsTry.branch, he]
          step as ⟨d, hd⟩
          have hdn : d.val = n := by scalar_tac
          have harg := ih d (hn.trans (congrArg Nat.succ hdn.symm))
          step with attached_arguments_spec src t parsed.span.stop d vt hb.2 harg as ⟨r, u, hp⟩
          obtain ⟨hm', vu, ha', hl', hr⟩ := hp
          have hm'' := hm'.trans hm
          simp only [hdn, hm] at hr
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            refine ⟨hm'', vu, ha.trans ha', hl.trans hl', ?_⟩
            cases e with
            | Miss => exact False.elim (attachedReply_ne_miss _ _ _ _ hr.2)
            | TooLarge => exact hr
            | Lexical _ | SyntaxError _ | Exhausted => simp [bindReply, hr, markReply]
          | Ok pair =>
            rcases pair with ⟨stop, args⟩
            obtain ⟨vs, rest, he, ⟨lo, hi, hargs⟩, ht'⟩ := hr
            simp [bindReply, he, markReply]
            apply Parser.parser_node_hit _ _ _ _ _ _ _ h32 hm'' vu (ha.trans ha') (hl.trans hl')
            · simp [ht', ht, Derivation.append]
            · have hstart : parsed.span.start.val ≤ stop.val := hb.1.trans lo
              have hstop : stop.val ≤ (specSource src).length := hi
              have hx := hname.grow (b := u.arena) ha'
              unfold Means at hx
              simp only at hargs
              simp [decodeNode, hstart, hstop, specSpan, decodeKind, hx, hargs, hs]

end seedbed_typescript.parser.types
