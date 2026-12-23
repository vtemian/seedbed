import Proofs.TypeScript.Parser.DriverParenMarker
import Proofs.TypeScript.Parser.DriverCursorRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.paren_arrow

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {first : Token} {mods : Option (Initial.Items Full.Node)} {types : Option Full.Delimited}
    {pos : Usize} {tr : Initial.Derivation} {ps : Full.Delimited} {params : full.Items}

theorem annotation_spec (ready : Ready src s t head ctx first mods types pos tr)
    (items : full.ItemsRel (specSource src) t params ps.items params.span.stop.val) :
    annotation head params pos ⦃ next =>
      Delivers src (head.lead.q.depth.val + 1) (cursorPost src first.span.start s (afterHead src ctx head
        (Initial.prependReply tr (Full.parenAfterList (specSource src) ctx
          (calls src head) first mods types ps pos.val)))) next t ⦄ := by
  rw [annotation, WP.spec_ok]
  let q := {head.lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (ready.children.cursorNode (q := q) .ReturnAnnotation rfl ready.mode ready.context ready.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) pos.val) t r u
    (calls src head .return_annotation ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ready.ext.trans more
  have kept := items.grow more.2.2.1
  unfold Full.parenAfterList
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume, reply.2, Initial.optReply, Initial.bindReply,
        Initial.prependReply]
      exact reject_spec ready.valid grow ready.saved rfl
    | Parse e =>
      cases e <;> simp only [driver.resume, resume]
      case TooLarge => exact reject_large grow reply
      case Miss =>
        simp only [reply.2, Initial.optReply, bind_hit, Full.prependReply_append]
        have next := ready.advance (next := pos) (last := {}) more
          ⟨Nat.le_refl _, ready.bounds.2⟩ (by simp [reply.1])
        exact marker_spec (ps := ps) (ty := none) next kept rfl
      all_goals
        rw [reply]
        simp only [Initial.optReply, Initial.bindReply, Initial.prependReply]
        exact reject_spec ready.valid grow ready.saved rfl
  | Ok value =>
    obtain ⟨v, _, last, hit, rel, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .return_annotation) rfl ready.bounds.2 hit
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel progress.1.le
    have next := ready.advance (next := item.stop) (last := last) more
      ⟨valid.lo.trans valid.gap, valid.bound⟩ tokens
    simp only [driver.resume, resume, unpacked, Std.bind_ok, hit, valid.end_eq, Initial.optReply,
      bind_hit, Full.prependReply_append]
    apply marker_spec (ps := ps) (ty := some v) next kept
    exact Option.map_eq_some_iff.mpr ⟨v, valid.node_rel.2.2, rfl⟩

end seedbed_typescript.parser.driver.paren_arrow
