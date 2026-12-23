import Proofs.TypeScript.Parser.FullLeaves
import Proofs.TypeScript.Parser.FullNames
import Spec.TypeScript.Full.MetaEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.keyword_head

open Spec.TypeScript

private theorem import_hit {s : full.Parser} {src : Source} {x : token.Token}
    (ctx : Initial.Context) (pos : Nat) (label : Alternative .import_head)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length) :
    primary.record s (full.project ctx) x .ImportKeyword ⦃ r out =>
      full.NodePost src s r out ((Full.importLeaf label).hit ctx pos (specToken x)) ⦄ := by
  exact primary.record_spec (x := x)
    (v := .inContext ctx (specSpan x.span) .importKeyword .nil)
    (marks := [⟨.import_head, label.val, pos, x.span.stop.val⟩]) h h32
    (by simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext]) rfl

theorem parse_import_head_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_import_head src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .import_head ctx q.pos.val) ⦄ := by
  unfold parse_import_head
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.run_import_head, Full.importHeadReply, hm]
    step as ⟨item, hi⟩
    simp only [specGoal] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := primary.scanned_bounds (x := x) hi.symm
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
        show specTokenKind .KwImport = .kwImport by rfl,
        show (specToken x).kind = specTokenKind x.kind by rfl]
      by_cases hk : specTokenKind x.kind = .kwImport
      · simp only [ite_eq_left hk]
        step as ⟨peek, hn⟩
        simp only [specGoal] at hn
        rw [show (specToken x).span.stop = x.span.stop.val by rfl, ← hn]
        cases peek with
        | Err e =>
          simp only [WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        | Ok y =>
          simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, beq_iff_eq,
            show (specToken y).kind = specTokenKind y.kind by rfl,
            show specTokenKind .LeftParen = .leftParen by rfl,
            show specTokenKind .Less = .less by rfl]
          by_cases hp : specTokenKind y.kind = .leftParen
          · simp only [ite_eq_left hp, hc]
            exact import_hit ctx q.pos.val ⟨"arguments", by decide⟩ h h32 hb
          simp only [ite_eq_right hp]
          by_cases ha : specTokenKind y.kind = .less
          · simp only [ite_eq_left ha, hc]
            exact import_hit ctx q.pos.val ⟨"angle", by decide⟩ h h32 hb
          simp only [ite_eq_right ha, WP.spec_ok]
          exact ⟨.refl h, rfl, rfl⟩
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_super_expression_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_super_expression src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .super_expression ctx q.pos.val) ⦄ := by
  unfold parse_super_expression
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.run_super_expression]
    step with primary.parse_super_keyword_spec src s { q with depth := d } ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext, ?_⟩
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      have hs := rel.1
      subst stop
      have marked (label : String) : full.NodePost (specSource src) s (.Ok p) t
          (Initial.markReply .super_expression label q.pos.val (.hit v p.span.stop.val tr)) :=
        ⟨ext, v, p.span.stop.val,
          { tr with marks := ⟨.super_expression, label, q.pos.val, p.span.stop.val⟩ :: tr.marks },
          rfl, rel, tokens⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      rw [hit, Full.superReply, hm, ← ext.1]
      step as ⟨peek, hn⟩
      simp only [specGoal] at hn
      rw [← hn]
      cases peek with
      | Err e =>
        simp only [WP.spec_ok]
        exact ⟨ext, rfl⟩
      | Ok x =>
        simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, beq_iff_eq,
          show (specToken x).kind = specTokenKind x.kind by rfl,
          show specTokenKind .LeftParen = .leftParen by rfl,
          show specTokenKind .Dot = .dot by rfl,
          show specTokenKind .LeftBracket = .leftBracket by rfl]
        by_cases hcall : specTokenKind x.kind = .leftParen
        · simp only [ite_eq_left hcall, WP.spec_ok]
          exact marked "call"
        simp only [ite_eq_right hcall]
        by_cases hdot : specTokenKind x.kind = .dot
        · simp only [ite_eq_left hdot, WP.spec_ok]
          exact marked "property"
        simp only [ite_eq_right hdot]
        by_cases helem : specTokenKind x.kind = .leftBracket
        · simp only [ite_eq_left helem, WP.spec_ok]
          exact marked "element"
        simp only [ite_eq_right helem, WP.spec_ok]
        exact ⟨ext, rfl⟩

private theorem retry {src : Source} {s t out : full.Parser} {r : core.result.Result full.Parsed error.ParseError}
    {answer : Initial.Reply Full.Node} (ext : full.Extends s t) (tokens : t.log.tokens = s.log.tokens)
    (post : full.NodePost src t r out answer) : full.NodePost src s r out answer := by
  obtain ⟨grow, result⟩ := post
  refine ⟨ext.trans grow, ?_⟩
  cases r with
  | Err e =>
    cases e
    case Miss => exact ⟨result.1.trans tokens, result.2⟩
    all_goals exact result
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, trace⟩ := result
    exact ⟨v, stop, tr, hit, rel, by rw [← tokens]; exact trace⟩

theorem parse_identifier_or_keyword_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_identifier_or_keyword src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .identifier_or_keyword ctx q.pos.val) ⦄ := by
  unfold parse_identifier_or_keyword
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.run_identifier_or_keyword, Full.identifierOrKeywordReply]
    step with primary.parse_property_identifier_spec src s { q with depth := d } ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      simp only [WP.spec_ok]
      rw [hit]
      exact ⟨ext, v, stop,
        { tr with marks := ⟨.identifier_or_keyword, "name", q.pos.val, stop⟩ :: tr.marks },
        rfl, rel, tokens⟩
    | Err e =>
      cases e
      case Miss =>
        rw [post.2, Initial.markReply, Initial.choiceReply]
        have mode : ctx.mode = specMode t.mode := by rw [ext.1, hm]
        refine WP.spec_mono (primary.fixed_leaf_spec src t q ctx mode hc ext.2.1 h32
          Full.hashIdentifier .PrivateIdentifier .Identifier rfl ?_ (by scalar_tac)) ?_
        · intro x hb
          simp [full.decodeNode, hb, full.fullFlags_project, Full.hashIdentifier, Full.Node.inContext]
        · rintro ⟨_, _⟩ retryPost
          exact retry ext post.1 retryPost
      case TooLarge =>
        simp only [WP.spec_ok]
        exact ⟨ext, post⟩
      all_goals
        simp only [WP.spec_ok]
        refine ⟨ext, ?_⟩
        rw [post]
        rfl

end seedbed_typescript.parser.keyword_head
