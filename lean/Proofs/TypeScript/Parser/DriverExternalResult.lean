import Proofs.TypeScript.Parser.DriverModuleStatement
import Spec.TypeScript.Full.ExternalReferenceRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.external

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem missing (src : Full.Read.Input) (ctx : Initial.Context) (start pos : Nat)
    (first : Initial.Derivation) :
    Initial.prependReply first (Full.externalOperand src ctx start pos (.fail .miss)) =
      Full.missingExpressionReply src ctx pos := by
  rw [Full.externalOperand, Full.recoverExpression_miss, Full.missingExpressionReply]
  cases Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem resume_spec (h : Ready src s t lead ctx pos first) (r : Reply)
    (hp : dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
      (calls src lead.q .module_specifier ctx pos.val)) :
    resume src u lead pos r ⦃ next out => delivers src s lead.q
      (Initial.prependReply first (Full.externalOperand src.spec ctx lead.start.val
        pos.val (calls src lead.q .module_specifier ctx pos.val))) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := h.ext.trans more
  have mode := h.mode.trans (congrArg specMode more.1.symm)
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, missing, resume]
        apply WP.spec_bind (missing_expression_spec src s u ctx pos mode grow
          (depth := lead.q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.push (tr := tr) more (valid.lo.trans valid.gap) valid.bound tokens
    rw [hit, valid.end_eq, Full.externalOperand]
    simp only [Full.recoverExpression, Initial.choiceReply, Full.import_bind_hit,
      Full.prependReply_append, resume, unpacked, Std.bind_ok, Full.externalFinish]
    apply WP.spec_bind (import_token.take_spec src u item.stop .RightParen .Required ctx
      mode more.2.1 True.intro)
    rintro ⟨answer, w⟩ ⟨ext, result⟩
    have allExt := grow.trans ext
    simp only [import_token.Mode.read, show specTokenKind .RightParen = .rightParen by rfl] at result
    cases answer with
    | Err e =>
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨allExt, ?_⟩
      cases e
      case Miss => exact False.elim (Full.import_required_noMiss result.2)
      case TooLarge => exact result
      all_goals rw [result]; rfl
    | Ok span =>
      obtain ⟨_, _, last, okClose, ⟨eq, rfl, _, lo, hi⟩, seen⟩ := result
      let n : full.Node := ⟨⟨lead.start, span.stop⟩, lead.q.context,
        .ExternalModuleReference item.node.id⟩
      let value := Full.Node.inContext ctx (specSpan n.span) .externalModuleReference (.child v .nil)
      have hd : full.decodeNode src.spec (full.decode src.spec w.nodes.val)
          n = some value := by
        have means := valid.node_rel.2.2.grow ext.2.2.1
        unfold full.Means at means
        rw [full.decodeNode, ite_eq_left ⟨ready.lo.trans lo, hi⟩]
        simp only [n, h.context, means]
        rfl
      rw [okClose, Full.import_bind_hit, eq]
      apply WP.spec_mono (publish_spec ext.2.1 h.width hd rfl)
      rintro ⟨next, out⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨p, rfl, hv⟩)⟩
      · exact Delivers.done ⟨allExt.trans bigger, Or.inl size⟩
      apply Delivers.done
      refine ⟨allExt.trans bigger, _, _, _, rfl, ⟨p, rfl, hv⟩, ?_⟩
      simp [log, seen, tokens, h.tokens, Initial.Derivation.append]

end seedbed_typescript.parser.driver.external
