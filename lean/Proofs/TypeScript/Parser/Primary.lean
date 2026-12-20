import Proofs.TypeScript.Parser.Group
import Proofs.TypeScript.Parser.PrimaryAtom
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

theorem primary_step (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : SmallerExpressions src depth) : PrimarySpec src depth := by
  intro s pos h
  unfold parse_primary_expression
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show depth.val ≠ 0 by scalar_tac)
    simp only [hn, run_primary]
    apply Post.choice (atom.primary_atom_spec src s pos h h32 (run grammar (specSource src) n))
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t ht vt _
    step as ⟨saved, hs⟩
    subst saved
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    have hdn : n = d.val := Nat.succ.inj (hn.symm.trans he)
    rw [hdn, ← ht]
    have smaller := ih d he
    step with group_spec src t pos d vt h32 smaller.expression as ⟨r, u, hu⟩
    apply Post.choice (Parser.parser_finish_spec (hu.mark .primary_expression "group" pos.val) vt)
    · intro r v hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro v hv vv _
    rw [← hv]
    rcases v with ⟨mode, log, arena⟩
    cases mode with
    | Ts => simp [specMode, Post, vv]
    | Tsx =>
      simp [specMode]
      apply WP.spec_mono (smaller.jsxElement ⟨.Tsx, log, arena⟩ pos vv)
      rintro ⟨_, _⟩ hp
      apply Post.mark
      exact hp

end seedbed_typescript.parser.postfix
