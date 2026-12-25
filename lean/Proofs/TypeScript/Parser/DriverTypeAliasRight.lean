import Proofs.TypeScript.Parser.DriverTypeAliasFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_alias

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {lead : type_declaration.Lead}
    {ctx : Initial.Context} {v : Token × Full.Node} {first : Initial.Derivation}
    {tail : Tail} {ps : Option Full.Delimited}

theorem after_body_spec [src.Fresh] (h : Ready src s t tail.lead ctx v first)
    (params : Resolved src t tail.params ps) (lo : tail.lead.start.val ≤ tail.pos.val)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.CursorValue src.spec tail.pos.val) t r u
      (Full.Read.run (Full.incremental Full.driverRules) src.spec tail.lead.q.depth.val
        .type_alias_body ctx tail.pos.val)) :
    after_body src u tail r ⦃ next out => Delivers src (tail.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.aliasRight src.spec
        ctx tail.pos.val tail.lead.q.depth.val Full.driverRules v ps))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  rw [Full.aliasRight]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_body, h.valid.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_body, failed, Std.bind_ok, WP.spec_ok] <;> apply Delivers.done
      all_goals refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ty, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    rw [hit, valid.end_eq, Full.import_cut_hit, Full.import_bind_hit, Full.prependReply_append]
    simp only [after_body, unpacked, Std.bind_ok]
    exact finish_spec (tail := tail) (h.grow (next := tr) more tokens) (params.grow more) lo
      item.node.id ty item.stop valid.node_rel.2.2 (valid.lo.trans valid.gap) valid.bound

theorem equal_spec [src.Fresh] (h : Ready src s t lead ctx v first) (items : Option full.Items) (pos : Usize)
    (params : Resolved src t items ps) (lo : lead.start.val ≤ pos.val) :
    equal src t lead items pos ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.aliasEqual src.spec
        ctx pos.val lead.q.depth.val Full.driverRules v ps))) next out ⦄ := by
  rw [equal, Full.aliasEqual]
  apply WP.spec_bind (type_close.required_spec src t pos .Equal ctx h.mode h.ext.2.1)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      erw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨_, rfl, advance, _⟩, seen⟩ := post
    have current := h.grow (next := tr) more seen
    let child := {lead.q with pos := ending}
    erw [hit, Full.import_bind_hit, Full.prependReply_append, WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children u child (.Node .TypeAliasBody) ctx rfl current.mode h.context more.2.1)
    intro r out post
    simp only [driver.resume, resume_type, resume]
    exact after_body_spec (tail := ⟨lead, items, ending⟩) current (params.grow more) (lo.trans advance)
      out r post

end seedbed_typescript.parser.driver.type_alias
