import Proofs.TypeScript.Parser.DriverImportDirect
import Proofs.TypeScript.Parser.FullImportClause
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_import

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem branch_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (x : token.Token)
    (kw : Token) (span : kw.span = ⟨lead.start.val, pos.val⟩)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    branch src t lead pos x ⦃ next u => delivers src s lead.q
      (Full.importBranch src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        kw (specToken x) pos.val first) next u ⦄ := by
  rw [branch, Full.importBranch]
  apply WP.spec_bind (clause.read_import_clause_spec src t {lead.q with pos}
    ctx h.mode h.context h.ext.2.1 h.width)
  rintro ⟨r, u⟩ ⟨more, post⟩
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      exact direct_spec (h.move more post.1) x kw span hs
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨h.ext.trans more, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok item =>
    obtain ⟨v, _, tr, hit, relation, seen⟩ := post
    have bounds := relation.2.2.bounds
    rw [relation.2.1] at bounds
    have ready := h.push (tr := tr) more ((Full.Read.run_hit_le hit).trans relation.1.le)
      bounds.2 seen
    have resolved : full.resolveOptional (full.decode src.spec u.nodes.val)
        (some item.id) = some (some v) := Option.map_eq_some_iff.mpr ⟨_, relation.2.2, rfl⟩
    rw [hit, relation.1, span]
    apply WP.spec_mono (module_source.from_spec (head := ⟨lead, .Import (some item.id)⟩)
      ready (.importing resolved) true)
    rintro ⟨_, _⟩ result
    exact result.tagged _ _ _

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .import_declaration ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_import_declaration _ rfl, Full.importDeclarationReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (static_import.read_spec src s q ctx hm hc h)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;>
      apply Delivers.done <;> refine ⟨ext, ?_⟩
    case Miss => exact ⟨post.1, by rw [post.2]⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨span, x⟩ := pair
    obtain ⟨⟨kw, next⟩, _, tr, hit, ⟨spanEq, nextEq, stopEq, lo, hi, hs⟩, tokens⟩ := post
    change next = specToken x at nextEq
    subst next
    rw [hit, stopEq]
    have ready : Ready src s t ⟨q, s.log.live, span.start⟩ ctx span.stop tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, lo, hi, tokens⟩
    exact branch_spec ready x kw spanEq hs

end seedbed_typescript.parser.driver.module_import
