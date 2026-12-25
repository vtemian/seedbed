import Proofs.TypeScript.Parser.DriverQueryRecovery
import Spec.TypeScript.Full.TypeQueryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_query

open Spec.TypeScript

theorem required_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    required src s q ⦃ r out => full.AtPost src.spec s r out
      (Initial.cutReply q.pos.val
        (Full.Read.run Full.grammar src.spec q.depth.val .entity_name ctx q.pos.val)) ⦄ := by
  unfold required
  step with entity.read_entity_name_spec src s q ctx hm hc h h32 as ⟨r, t, answer⟩
  obtain ⟨ext, post⟩ := answer
  cases r with
  | Err e =>
    cases e <;> simp only [WP.spec_ok] <;> refine ⟨ext, ?_⟩
    case Miss => rw [post.2]; rfl
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨n, stop, tr, hit, rel, tokens⟩ := post
    rw [WP.spec_ok, hit]
    exact ⟨ext, n, stop, tr, rfl, rel, tokens⟩

theorem subject_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (next : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hi : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken next)) :
    subject src s q next ⦃ r out => full.AtPost src.spec s r out
      (Full.queryNameReply src.spec ctx q.pos.val q.depth.val (specToken next)) ⦄ := by
  have checked := required_spec src s q ctx hm hc h h32
  simp only [subject, named.property_word_eq, Std.bind_ok, kind_ne,
    Full.queryNameReply, Full.Read.requiredPropertyReply, hi, hc,
    show (full.project ctx).type_probe = ctx.flags.typeProbe by rfl,
    show (specToken next).kind = specTokenKind next.kind by rfl,
    show specTokenKind .Eof = .eof by rfl]
  cases Full.propertyWord (specToken next)
  · cases ctx.flags.typeProbe
    · by_cases he : specTokenKind next.kind = .eof
      · have hb : (specTokenKind next.kind == .eof) = true := by simp [he]
        simp only [ite_eq_left he, hb, Bool.not_false, Bool.false_and, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        exact checked
      · have hb : (specTokenKind next.kind == .eof) = false := by simp [he]
        simp only [ite_eq_right he, hb, Bool.not_false, Bool.false_and, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl⟩
    · have range := (reader.scan_valid hi).1.1.bounds
      exact missing_spec src s q ctx hm hc h h32 (range.1.trans range.2)
  · simp only [Bool.not_true, Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact checked

end seedbed_typescript.parser.driver.type_query
