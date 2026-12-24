import Proofs.TypeScript.Parser.DriverSourceOwner
import Proofs.TypeScript.Lexical.LineBreak
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_source

open Spec.TypeScript

open module_statement

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {source : module_source.Source} {v : Full.Node}
  {owner : Full.SourceOwner}

private theorem allowed_eq (exported : Bool) (x : token.Token) :
    allowed exported x = ok (Full.sourceAllowsAttributes exported (specToken x)) := by
  have line : x.preceding_line_break = ok (specToken x).precedingLineBreak := by
    have toEq {m : Result Bool} {v : Bool} (hr : m ⦃ r => r = v ⦄) : m = ok v := by
      cases m <;> simp_all
    exact toEq (token.Token.preceding_line_break_spec x)
  simp only [allowed, Full.sourceAllowsAttributes, line, Std.bind_ok, kind_eq,
    show specTokenKind .KwWith = .kwWith by rfl, show (specToken x).kind = specTokenKind x.kind by rfl]
  cases (specToken x).precedingLineBreak <;> cases exported <;>
    by_cases hw : specTokenKind x.kind = .kwWith <;> simp [hw]

private theorem after_attrs_spec (h : Ready src s t source.head.lead ctx source.pos first)
    (valid : Owner.Valid (specSource src) t source.head.owner owner)
    (hs : full.Means (specSource src) t source.node v) (r : Reply)
    (post : dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
      (calls src source.head.lead.q .module_attributes
        (Full.moduleScope ctx owner.exported) source.pos.val)) :
    after_attrs src u source r ⦃ next out => delivers src s source.head.lead.q
      (Initial.prependReply first (Full.sourceAttributes (specSource src) ctx
        source.head.lead.start.val source.pos.val source.head.lead.q.depth.val owner v
        (calls src source.head.lead.q .module_attributes
          (Full.moduleScope ctx owner.exported) source.pos.val))) next out ⦄ := by
  obtain ⟨more, result⟩ := post
  have grow := h.ext.trans more
  rw [Full.sourceAttributes]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_attrs, h.saved]
      exact pending_spec h.log grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2, Initial.optReply, Initial.bindReply_pure]
        exact complete_spec (source := source) (h.move more result.1) (valid.grow more)
          (hs.grow more.2.2.1) (key := none) (attrs := none) rfl
      all_goals
        simp only [after_attrs, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨attrs, _, tr, hit, ⟨a, rfl, relation⟩, seen⟩ := result
    have limits := relation.2.2.bounds
    rw [relation.2.1] at limits
    have ready := h.push (tr := tr) more ((Initial.run_hit_le hit).trans relation.1.le)
      limits.2 seen
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some a.id) = some (some attrs) := Option.map_eq_some_iff.mpr ⟨_, relation.2.2, rfl⟩
    rw [hit, relation.1, Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
    exact complete_spec (source := source) ready (valid.grow more) (hs.grow more.2.2.1) resolved

theorem attached_spec (h : Ready src s t source.head.lead ctx source.pos first)
    (valid : Owner.Valid (specSource src) t source.head.owner owner)
    (hs : full.Means (specSource src) t source.node v) :
    attached src t source ⦃ next u => delivers src s source.head.lead.q
      (Initial.prependReply first (Full.sourceAttached (specSource src) ctx
        source.head.lead.start.val source.pos.val source.head.lead.q.depth.val owner v
        (calls src source.head.lead.q))) next u ⦄ := by
  let c := Full.moduleScope ctx owner.exported
  have mode : c.mode = specMode t.mode := (scope_mode _ _).trans h.mode
  rw [attached, Full.sourceAttached]
  apply WP.spec_bind (scanner.scan_correct src source.pos .Normal t.mode)
  intro item hi
  simp only [specGoal, ← mode] at hi
  rw [← hi]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, valid.exported_eq, allowed_eq, Std.bind_ok]
    cases Full.sourceAllowsAttributes owner.exported (specToken x)
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Full.sourceAttributes,
        Initial.optReply, Initial.bindReply_pure]
      exact complete_spec (source := source) h valid hs (key := none) (attrs := none) rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.context, scope_eq, Std.bind_ok, WP.spec_ok]
    let q := {source.head.lead.q with pos := source.pos, context := full.project c}
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children.node (q := q) .ModuleAttributes rfl mode rfl h.ext.2.1)
    intro r out result
    rw [driver.resume, resume_module]
    exact after_attrs_spec (source := source) h valid hs r result

end seedbed_typescript.parser.driver.module_source
