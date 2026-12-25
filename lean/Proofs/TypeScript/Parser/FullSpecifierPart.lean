import Proofs.TypeScript.Parser.FullSpecifierAlias
import Spec.TypeScript.Full.ReadSpecifierRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.specifier

open Spec.TypeScript

def PartRel (src : Source) (out : full.Parser) (p : Part) (v : Full.Specifier) (stop : Nat) : Prop :=
  p.start.val = v.start ∧ p.is_type_only = v.isTypeOnly ∧
    full.resolveOptional (full.decode src out.nodes.val) p.property = some v.property ∧
    NameRel src out (p.token, p.«name») (v.token, v.«name») stop

private theorem required_eq (k : token.TokenKind) (typed : Bool) :
    core.cmp.PartialEq.ne.trait_default token.TokenKind.Insts.CoreCmpPartialEqTokenKind k
        (if typed then .KwAs else .KwType) =
      ok (specTokenKind k != (if typed then .kwAs else .kwType)) := by
  have special : specTokenKind (if typed then .KwAs else .KwType) =
      (if typed then .kwAs else .kwType) := by cases typed <;> rfl
  rw [kind_ne, special]
  by_cases hk : specTokenKind k = (if typed then .kwAs else .kwType) <;> simp [hk]

theorem part_body_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (start : Usize) (typed aliased : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    part_body src s q start (typed, aliased) ⦃ r out =>
      full.RawPost (PartRel (specSource src.src)) s r out
        (Full.Read.partBodyReply src.spec ctx q.pos.val q.depth.val start.val typed aliased) ⦄ := by
  dsimp only [part_body, Full.Read.partBodyReply]
  cases aliased
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (specifier_name_spec src s q false ctx hm hc h h32)
    rintro ⟨r, out⟩ ⟨ext, post⟩
    cases r with
    | Err e =>
      cases e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> refine ⟨ext, ?_⟩
      case Miss => rw [post.2]
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok p =>
      obtain ⟨x, child⟩ := p
      obtain ⟨⟨word, node⟩, stop, tr, hit, rel, tokens⟩ := post
      simp [core.result.Result.Insts.CoreOpsTry.branch, hit]
      exact ⟨ext, _, stop, tr, rfl, ⟨rfl, rfl, rfl, rel⟩, tokens⟩
  · simp only [↓reduceIte, Full.Read.aliasChoiceReply]
    apply WP.spec_bind (reader.scan_spec src q.pos .Normal s.mode)
    intro item hi
    simp only [specGoal, Full.Read.scan] at hi
    rw [hm, ← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok first =>
      have choose : (if typed then ok token.TokenKind.KwAs else ok token.TokenKind.KwType) =
          ok (if typed then .KwAs else .KwType) := by cases typed <;> rfl
      simp only [specScan, choose, Std.bind_ok, required_eq,
        show (specToken first).kind = specTokenKind first.kind by rfl]
      let required := specTokenKind first.kind != (if typed then .kwAs else .kwType)
      apply WP.spec_bind (alias_names_spec src s q required ctx hm hc h h32)
      rintro ⟨r, out⟩ ⟨ext, post⟩
      cases r with
      | Err e =>
        cases e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> refine ⟨ext, ?_⟩
        case TooLarge => exact post
        case Miss => rw [post]
        all_goals rw [post]; rfl
      | Ok p =>
        obtain ⟨key, x, child⟩ := p
        obtain ⟨⟨value, word, node⟩, stop, tr, hit, rel, tokens⟩ := post
        simp [core.result.Result.Insts.CoreOpsTry.branch]
        rw [hit]
        refine ⟨ext, ⟨start.val, typed, some value, word, node⟩, stop, tr, rfl,
          ⟨rfl, rfl, ?_, rel.2⟩, tokens⟩
        exact congrArg (Option.map some) rel.1

theorem part_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (typed aliased : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    part src s q typed aliased ⦃ r out => full.RawPost (PartRel (specSource src.src)) s r out
      (Full.Read.partReply src.spec ctx q.pos.val q.depth.val typed aliased) ⦄ := by
  unfold part Full.Read.partReply
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok first =>
    cases typed
    · simp only [specScan, Bool.false_eq_true, ↓reduceIte]
      exact part_body_spec src s q first.span.start false aliased ctx hm hc h h32
    · simp only [specScan, ↓reduceIte, kind_ne, Std.bind_ok,
        show (specToken first).kind = specTokenKind first.kind by rfl,
        show specTokenKind .KwType = .kwType by rfl]
      by_cases hk : specTokenKind first.kind = .kwType
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      step with trace.Trace.push_entries s.log first h as ⟨r, l, hl⟩
      rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply WP.spec_mono (part_body_spec src { s with log := l } { q with pos := first.span.stop }
        first.span.start true aliased ctx hm hc hv h32)
      rintro ⟨_, _⟩ post
      exact full.RawPost.prepend (full.Extends.append_log (s := s) hv ht) (by simp [ht]) post

end seedbed_typescript.parser.specifier
