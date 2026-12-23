import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.FullJumpValue
import Spec.TypeScript.Full.StatementOperandRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jump_value

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {start : Usize} {kind : full.Kind} {d : Nat} {first : Initial.Derivation}

theorem finish_spec (build : Nat → Full.Node)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (lo : start.val ≤ q.pos.val) (hi : q.pos.val ≤ (specSource src).length)
    (read : ∀ u, full.Extends t u → ∀ stop : Usize, start.val ≤ stop.val →
      stop.val ≤ (specSource src).length →
      full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        ⟨⟨start, stop⟩, q.context, kind⟩ = some (build stop.val)) :
    finish src t q start kind ⦃ next out => Delivers src d
      (nodePost src s (Initial.prependReply first
        (Full.statementFinish (specSource src) ctx q.pos.val q.depth.val build))) next out ⦄ := by
  rw [finish, Full.statementFinish]
  apply WP.spec_bind (jump.checked_stop_spec src t q ctx hm hc ext.2.1 hi)
  rintro ⟨r, out⟩ ⟨more, post⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.checkedStopReply_committed post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
    have hd := read out more ending (lo.trans limits.1) limits.2
    apply WP.spec_mono (publish_spec grow.2.1 h32 hd (full.decodeNode_span hd))
    rintro ⟨next, final⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    rw [hit]
    apply Delivers.done
    exact ⟨grow.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩,
      by simp [log, seen, ht, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.jump_value
