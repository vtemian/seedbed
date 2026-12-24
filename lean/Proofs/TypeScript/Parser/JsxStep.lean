import Proofs.TypeScript.Parser.ExpressionStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx

open Spec.TypeScript Spec.TypeScript.Initial

theorem jsx_gate {src : Slice U8} {s : Parser} {depth : Usize} {answer : Reply Node}
    (h : s.log.Valid) (owner : Rule) (label : String) (pos : Usize)
    (fn : Slice U8 → Parser → Usize → Usize → Computation Parsed)
    (reply : Source → Context → Nat → Nat → Reply Node)
    (body : ∀ d : Usize, depth.val = d.val + 1 → fn src s pos d ⦃ r out =>
      NodeBodyPost (specSource src) s r out
        (reply (specSource src) (.root (specMode s.mode)) d.val pos.val) ⦄)
    (hz : depth = 0#usize → answer = .fail .exhausted)
    (hs : ∀ n : Nat, depth.val = n + 1 → answer = if specMode s.mode = .tsx then
      markReply owner label pos.val (reply (specSource src) (.root (specMode s.mode)) n pos.val)
      else .fail .miss) :
    (if depth = 0#usize then ok ((.Err .Exhausted : Outcome Parsed), s) else do
      let (m, b) ← match s.mode with
        | .Ts => ok (token.Mode.Ts, true)
        | .Tsx => ok (token.Mode.Tsx, false)
      if b then ok (.Err .Miss, { s with mode := m }) else
        let saved ← s.log.checkpoint
        let d ← depth - 1#usize
        let (r, t) ← fn src { s with mode := m } pos d
        t.finish saved r) ⦃ r out => NodePost (specSource src) s r out answer ⦄ := by
  split
  next he => simp [hz he, NodePost, Post, h]
  next =>
    rcases s with ⟨mode, log, arena⟩
    cases mode with
    | Ts =>
      have he : depth.val = depth.val - 1 + 1 := by scalar_tac
      simp [hs _ he, specMode, NodePost, Post, h]
    | Tsx =>
      simp
      step as ⟨saved, ht⟩
      subst saved
      step as ⟨d, hd⟩
      have he : depth.val = d.val + 1 := by scalar_tac
      rw [hs d.val he, ite_eq_left (by rfl)]
      step with body d he as ⟨r, t, hp⟩
      exact Parser.parser_finish_spec (hp.mark owner label pos.val) h

end seedbed_typescript.parser.jsx
