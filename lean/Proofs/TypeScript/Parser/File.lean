import Proofs.TypeScript.Parser.FileEval
import Proofs.TypeScript.Parser.Statement
import Proofs.TypeScript.Parser.StatementBounds
import Spec.TypeScript.Fuel
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

private abbrev LoopResult :=
  Parser × alloc.vec.Vec tree.NodeId × Usize × error.ParseError

private def finish (pos : Usize) (result : LoopResult) : Outcome tree.Items × Parser :=
  let (s, ids, stop, e) := result
  match e with
  | .Miss => (.Ok ⟨⟨pos, stop⟩, ids, false⟩, s)
  | other => (.Err other, s)

private theorem finish_ne_miss (pos : Usize) (result : LoopResult) :
    (finish pos result).1 ≠ .Err .Miss := by
  obtain ⟨s, ids, stop, e⟩ := result
  cases e <;> simp [finish]

private theorem loop_spec (src : Slice U8) (depth pos : Usize) (h32 : U32.max < Usize.max)
    (n : Nat) (s : Parser) (ids : alloc.vec.Vec tree.NodeId) (stop : Usize) (done : List Node)
    (hv : s.log.Valid) (hlo : pos.val ≤ stop.val)
    (hn : (specSource src).length - stop.val < n) (hlen : ids.val.length ≤ stop.val)
    (hids : Resolved (specSource src) s.arena ids.val done) :
    parse_file_loop depth src s ids stop ⦃ result =>
      let p := finish pos result
      Post false (fun xs => xs.span.stop.val) (ItemsRel (specSource src)) s p.1 p.2
        (gatherReply (elements pos.val) done
          (gather (run grammar (specSource src) depth.val .statement (.root (specMode s.mode)))
            stop.val n)) ⦄ := by
  induction n generalizing s ids stop done with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n more =>
    unfold parse_file_loop
    step with statement.parse_statement_spec src s stop depth hv h32 as ⟨r, t, hp⟩
    obtain ⟨hm, vt, ha, hl, hr⟩ := hp
    have past := @statement.statement_past_end (specSource src) stop.val (.root (specMode s.mode)) depth.val
    cases r with
    | Err e =>
      cases e with
      | Miss =>
        have hhi : stop.val ≤ (specSource src).length := by
          apply Nat.le_of_not_gt
          intro h
          rcases past h with he | he <;> simp [hr.2] at he
        have hs := hids.grow (b := t.arena) ha
        simp only [WP.spec_ok, finish, gatherReply, gather, hr.2, bindReply, List.append_nil]
        refine ⟨hm, vt, ha, hl, _, {}, rfl, ?_, by simp [hr.1 rfl]⟩
        simp [ItemsRel, decodeItems, specSpan, elements, hs, hlo, hhi]
      | TooLarge =>
        simp only [WP.spec_ok, finish]
        exact ⟨hm, vt, ha, hl, hr⟩
      | Lexical _ | SyntaxError _ | Exhausted =>
        simp only [WP.spec_ok, finish]
        exact ⟨hm, vt, ha, hl, by rw [gather, hr]; rfl⟩
    | Ok p =>
      obtain ⟨v, tr, he, hx, ht⟩ := hr
      have hhi : stop.val ≤ (specSource src).length := by
        apply Nat.le_of_not_gt
        intro h
        rcases past h with h | h <;> rw [he] at h <;> contradiction
      obtain ⟨hlt, _⟩ := run_progress (by rfl) hhi he
      rw [gatherReply_next _ _ n he hlt]
      step with alloc.vec.Vec.push_spec ids p.id (by scalar_tac) as ⟨ids', hid⟩
      have hvalues : Resolved (specSource src) t.arena ids'.val (done ++ [v]) := by
        rw [hid]
        exact (hids.grow ha).push hx.2
      have hn' : (specSource src).length - p.span.stop.val < n := by scalar_tac
      have hlen' : ids'.val.length ≤ p.span.stop.val := by simp [hid]; scalar_tac
      apply WP.spec_mono (more t ids' p.span.stop (done ++ [v]) vt (hlo.trans hlt.le) hn' hlen' hvalues)
      intro result h
      rw [hm] at h
      apply Post.prepend _ hm ha hl ht
      exact h

theorem parse_file_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_file src s pos depth ⦃ r out =>
      Post true (fun xs => xs.span.stop.val) (ItemsRel (specSource src)) s r out
        (run grammar (specSource src) depth.val .file (.root (specMode s.mode)) pos.val) ⦄ := by
  unfold parse_file
  split
  next hz =>
    subst depth
    simp [Post, run, h]
  next =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_elements]
    apply Post.tagged
    apply WP.spec_bind (loop_spec src d pos h32 _ s (alloc.vec.Vec.new _) pos []
      h (by simp) (Nat.lt_succ_self _) (Nat.zero_le _) rfl)
    intro result hp
    have hh := Post.close hp (finish_ne_miss pos result)
    obtain ⟨t, ids, stop, e⟩ := result
    cases e <;> apply (WP.spec_ok _).mpr <;> exact hh

end seedbed_typescript.parser.file
