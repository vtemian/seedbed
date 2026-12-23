import Proofs.TypeScript.Parser.FullAccessName
import Spec.TypeScript.Full.QualifiedRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.qualified

open Spec.TypeScript

theorem checked_property_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (k : token.TokenKind) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    checked_property src s q k ⦃ r out => full.NodePost (specSource src) s r out
      (Full.checkedPropertyReply ctx q.pos.val (specTokenKind k)
        (Initial.run Full.grammar (specSource src) q.depth.val .property_access ctx q.pos.val)) ⦄ := by
  unfold checked_property
  apply WP.spec_bind (named.parse_property_access_spec src s q ctx hm hc h h32)
  rintro ⟨r, out⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    cases e <;> simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> refine ⟨ext, ?_⟩
    case Miss => rw [post.2]; rfl
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    have probe : q.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
    simp only [error.cut, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
      core.result.Result.Insts.CoreOpsTry.branch, probe, kind_eq,
      show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl,
      Full.checkedPropertyReply, hit, Initial.cutReply]
    cases ctx.flags.typeProbe
    · by_cases hk : specTokenKind k = .privateIdentifier
      · simp [hk]
        have hs : v.span.stop = p.span.stop.val := congrArg Span.stop rel.2.1
        exact ⟨ext, congrArg (fun pos => (Initial.Reply.fail (.syntaxError pos) :
          Initial.Reply Full.Node)) hs⟩
      · simp [hk]
        exact ⟨ext, v, stop, tr, rfl, rel, tokens⟩
    · simp
      exact ⟨ext, v, stop, tr, rfl, rel, tokens⟩

private theorem missing_property (src : Source) (s : full.Parser) (ctx : Initial.Context)
    (pos : Usize) (h : s.log.Valid) (h32 : U32.max < Usize.max) (bound : pos.val ≤ src.length) :
    full.Parser.push s ⟨⟨pos, pos⟩, full.project ctx, .Identifier⟩ ⦃ r out =>
      full.NodePost src s r out
        (.hit (Full.Node.inContext ctx ⟨pos.val, pos.val⟩ .identifier (.derived .nil)) pos.val {}) ⦄ := by
  refine full.push_node_spec (.refl h) h32 ?_ rfl ?_
  · rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) bound)]
    rfl
  · simp

theorem qualified_property_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (next : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hi : Initial.scan (specSource src) q.pos.val .normal ctx.mode = .ok (specToken next)) :
    qualified_property src s q next ⦃ r out => full.NodePost (specSource src) s r out
      (Full.qualifiedPropertyReply ctx q.pos.val (specToken next)
        (Initial.run Full.grammar (specSource src) q.depth.val .property_access ctx q.pos.val)) ⦄ := by
  have checked := checked_property_spec src s q ctx next.kind hm hc h h32
  simp only [qualified_property, named.property_word_eq, Std.bind_ok, kind_ne,
    Full.qualifiedPropertyReply, hc, show (full.project ctx).type_probe = ctx.flags.typeProbe by rfl,
    show (specToken next).kind = specTokenKind next.kind by rfl,
    show specTokenKind .Eof = .eof by rfl]
  cases Full.propertyWord (specToken next)
  · cases ctx.flags.typeProbe
    · by_cases he : specTokenKind next.kind = .eof
      · simp only [ite_eq_left he, Bool.false_eq_true, ↓reduceIte]
        exact checked
      · simp only [ite_eq_right he, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl⟩
    · have bounds := (Initial.scan_valid hi).1.1.bounds
      exact missing_property (specSource src) s ctx q.pos h h32 (Nat.le_trans bounds.1 bounds.2)
  · exact checked

end seedbed_typescript.parser.qualified
