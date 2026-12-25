import Proofs.TypeScript.Parser.FullJsxWord
import Proofs.TypeScript.Parser.FullQualifiedProperty
import Spec.TypeScript.Full.ReadJsxMember
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

theorem member_dot_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (pos : Usize) :
    member_dot src pos s.mode ⦃ r => jsx_word.WordPost s r
      (Full.jsxMemberDot
        (Initial.Doc.Reader.scan ⟨specMode s.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal)) ⦄ := by
  unfold member_dot
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.lexical (specLexError e), rfl, rfl⟩
  | Ok x =>
    simp only [specScan, Full.jsxMemberDot, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Dot = .dot by rfl]
    by_cases hd : specTokenKind x.kind = .dot
    · simp only [ite_eq_left hd, WP.spec_ok]
      rfl
    · simp only [ite_eq_right hd, WP.spec_ok]
      exact ⟨.miss, rfl, rfl, rfl⟩

theorem member_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    member_name src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.jsxMemberProperty src.spec ctx q.pos.val q.depth.val) ⦄ := by
  unfold member_name Full.Read.jsxMemberProperty
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, named.property_word_eq, Std.bind_ok,
      show (specToken x).flags.fixed = x.flags.fixed by rfl,
      show (specToken x).flags.braced = x.flags.braced by rfl]
    cases x.flags.fixed <;> cases x.flags.braced <;>
      cases Full.propertyWord (specToken x) <;> simp
    all_goals try exact ⟨.refl h, rfl⟩
    step with named.read_property_access_spec src s q ctx hm hc h h32 as ⟨r, out, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      cases e <;> simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> refine ⟨ext, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      simp only [error.cut, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        kind_eq, hit, Initial.cutReply, show (specToken x).kind = specTokenKind x.kind by rfl,
        show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
      by_cases hk : specTokenKind x.kind = .privateIdentifier
      · simp [hk]
        have hs : v.span.stop = p.span.stop.val := congrArg Span.stop rel.2.1
        exact ⟨ext, congrArg (fun pos => (Initial.Reply.fail (.syntaxError pos) :
          Initial.Reply Full.Node)) hs⟩
      · simp [hk]
        exact ⟨ext, v, stop, tr, rfl, rel, tokens⟩

theorem member_step_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (head : full.Parsed) (dot : token.Token) (node : Full.Node)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel (specSource src.src) s head node head.span.stop.val)
    (left : head.span.stop.val ≤ dot.span.stop.val)
    (right : dot.span.stop.val ≤ (specSource src.src).length) :
    member_step src s q head dot ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.jsxMemberStep ctx node
        (Full.Read.jsxMemberSuffix src.spec ctx q.depth.val (specToken dot))) ⦄ := by
  unfold member_step Full.Read.jsxMemberSuffix
  rw [show (specToken dot).span.stop = dot.span.stop.val by rfl]
  step with trace.Trace.push_entries s.log dot h as ⟨r, log, hl⟩
  rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  have app := full.Extends.append_log (s := s) hv ht
  step with member_name_spec src { s with log } { q with pos := dot.span.stop }
    ctx hm hc hv h32 as ⟨r, t, hp⟩
  obtain ⟨ext, post⟩ := hp
  have grow := app.trans ext
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.Read.jsxMemberProperty_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨v, stop, tr, hit, ⟨rfl, nameSpan, child⟩, tokens⟩ := post
    have progress := Full.Read.run_progress Full.grammar_checked (r := .property_access)
      rfl right (Full.Read.jsxMemberProperty_hit hit)
    have start : head.span.start.val ≤ head.span.stop.val := by
      simpa only [rel.2.1, specSpan] using rel.2.2.bounds.1
    have span := Nat.le_trans start (Nat.le_trans left progress.1.le)
    have base := rel.2.2.grow (b := t) grow.2.2.1
    unfold full.Means at base child
    simp only [Std.bind_ok, hc, hit, Initial.prependReply, Full.jsxMemberStep,
      Full.Node.jsxMember, rel.2.1, nameSpan]
    refine full.push_node_spec grow h32 ?_ rfl ?_
    · erw [full.decodeNode, ite_eq_left (And.intro span progress.2)]
      simp only [base, child]
      rfl
    · simpa [ht, Initial.Derivation.append] using tokens

end seedbed_typescript.parser.jsx_member
