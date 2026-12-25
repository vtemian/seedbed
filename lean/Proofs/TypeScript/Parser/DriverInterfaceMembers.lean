import Proofs.TypeScript.Parser.DriverInterfaceClose
import Spec.TypeScript.Full.CompoundRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.interface

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {header : Header} {ctx : Initial.Context}
  {v : Token × Full.Node} {ps : Option Full.Delimited} {pos stop : Nat} {first tr : Initial.Derivation}
  {tail : Tail} {bases : Option (Initial.Items Full.Node)}

private theorem after_members_spec [src.Fresh] (h : Ready src s t tail.header ctx v ps tail.pos.val first)
    (clauses : Related src t tail.clauses bases) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.MembersValue src.spec) t r u
      (calls src tail.header .type_member_list ctx tail.pos.val)) :
    after_members src u tail r ⦃ next out => Delivers src (tail.header.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.cutReply tail.pos.val
          (calls src tail.header .type_member_list ctx tail.pos.val)) fun members last =>
          Full.interfaceClose src.spec ctx last v ps bases members))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_members, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_members, failed, Std.bind_ok, WP.spec_ok] <;> apply Delivers.done
      all_goals refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ms, _, tr, hit, ⟨items, rfl, listed⟩, seen⟩ := post
    have span := Full.incremental_type_member_list_span hit
    have rel := listed.bounded (by rw [span]; exact h.hi)
    have low := (Full.Read.run_hit_le hit).trans rel.1.le
    have current := h.push (tr := tr) more low rel.bounds.2 seen
    rw [hit, rel.1, Full.import_cut_hit, Full.import_bind_hit, Full.prependReply_append]
    exact close_spec (tail := tail) current (full.resolveOptionalItems_grow clauses more.2.2.1)
      ⟨rfl, rel.2⟩

theorem members_spec [src.Fresh] {pos : Usize} {items : Option full.Items}
    (h : Ready src s t header ctx v ps pos.val first)
    (clauses : Related src t items bases) :
    members src t header items pos ⦃ next out => Delivers src (header.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.interfaceMembers
        src.spec ctx pos.val (calls src header) v ps bases))) next out ⦄ := by
  rw [members, Full.interfaceMembers]
  apply WP.spec_bind (type_close.required_spec src t pos .LeftBrace ctx h.mode h.ext.2.1)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  simp only [show specTokenKind .LeftBrace = .leftBrace by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      rw [post]
      rfl
  | Ok opening =>
    obtain ⟨_, _, tr, hit, ⟨_, rfl, advance, bound⟩, seen⟩ := post
    have current := h.push (tr := tr) more advance bound seen
    let child : full.Request := ⟨opening, header.depth, header.context⟩
    erw [hit, Full.import_bind_hit, Full.prependReply_append, WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children u child (.Items .TypeMemberList) ctx rfl current.mode h.context more.2.1)
    intro r out post
    simp only [driver.resume, resume_type, resume]
    exact after_members_spec (tail := ⟨header, items, opening⟩) current
      (full.resolveOptionalItems_grow clauses more.2.2.1) out r post

end seedbed_typescript.parser.driver.interface
