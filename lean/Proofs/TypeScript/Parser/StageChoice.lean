import Proofs.TypeScript.Parser.Dispatch
import Spec.TypeScript.Combinators
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.dispatch

open Spec.TypeScript

def OptionalPost {B : Type} (src : Source) (s : full.Parser)
    (r : core.result.Result (Option Value) StageError) (out : full.Parser)
    (answer : Initial.Reply B) : Prop :=
  match r with
  | .Ok none => StagePost (ValueRel src) s (.Err (.Parse .Miss)) out answer
  | .Ok (some p) => StagePost (ValueRel src) s (.Ok p) out answer
  | .Err e => e ≠ .Parse .Miss ∧ StagePost (ValueRel src) s (.Err e) out answer

def OptRel {B : Type} (src : Source) (pos : Nat) (out : full.Parser)
    (r : Option Value) (x : Option B) (stop : Nat) : Prop :=
  match r, x with
  | none, none => stop = pos
  | some p, some v => ValueRel src out p v stop
  | _, _ => False

theorem OptionalPost.agrees {B : Type} {src : Source} {s out : full.Parser} {r}
    {answer : Initial.Reply B} (h : OptionalPost src s r out answer) (pos : Nat) :
    StagePost (OptRel src pos) s r out (Initial.optReply pos answer) := by
  cases r with
  | Ok x =>
    cases x with
    | none =>
      obtain ⟨ext, tokens, rfl⟩ := h
      exact ⟨ext, none, pos, {}, rfl, rfl, by simp [tokens]⟩
    | some p =>
      obtain ⟨ext, v, stop, tr, rfl, rel, tokens⟩ := h
      exact ⟨ext, some v, stop, tr, rfl, rel, tokens⟩
  | Err err =>
    obtain ⟨hne, ext, hr⟩ := h
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d =>
      obtain ⟨ht, rfl⟩ := hr
      exact ⟨ht, rfl⟩
    | Parse e =>
      cases e <;> simp only [full.FailurePost] at hr ⊢
      case Miss => contradiction
      case TooLarge => exact hr
      all_goals rw [hr]; rfl

theorem parse_optional_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_optional src s q d ⦃ r out => OptionalPost (specSource src) s r out
      (Initial.run Full.stage (specSource src) q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  unfold parse_optional
  step with parse_rule_spec src s q d ctx hm hc h h32 as ⟨r, t, hp⟩
  cases r with
  | Ok p =>
    simp only [WP.spec_ok]
    exact hp
  | Err err =>
    cases err with
    | Pending d =>
      simp only [WP.spec_ok]
      exact ⟨by simp, hp⟩
    | Parse e =>
      cases e <;> simp only [WP.spec_ok]
      case Miss => exact hp
      all_goals exact ⟨by simp, hp⟩

def ChoicePost {B C : Type} (src : Source) (s : full.Parser)
    (r : core.result.Result Value StageError) (out : full.Parser)
    (a : Initial.Reply B) (b : Initial.Reply C) : Prop :=
  match a with
  | .fail .miss => StagePost (ValueRel src) s r out b
  | _ => StagePost (ValueRel src) s r out a

private theorem choice_err {B C : Type} {src : Source} {s out : full.Parser} {e : StageError}
    {a : Initial.Reply B} (b : Initial.Reply C) (hne : e ≠ .Parse .Miss)
    (h : StagePost (ValueRel src) s (.Err e) out a) :
    ChoicePost src s (.Err e) out a b := by
  obtain ⟨ext, hr⟩ := h
  cases e with
  | Pending d =>
    obtain ⟨ht, rfl⟩ := hr
    exact ⟨ext, ht, rfl⟩
  | Parse e =>
    cases e <;> simp only [full.FailurePost] at hr
    case Miss => contradiction
    case TooLarge =>
      cases a with
      | hit => exact ⟨ext, hr⟩
      | fail reason => cases reason <;> exact ⟨ext, hr⟩
    all_goals rw [hr]; exact ⟨ext, rfl⟩

private theorem retry {B : Type} {src : Source} {s t out : full.Parser} {r}
    {answer : Initial.Reply B} (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens)
    (h : StagePost (ValueRel src) t r out answer) :
    StagePost (ValueRel src) s r out answer := by
  obtain ⟨ext', hr⟩ := h
  refine ⟨ext.trans ext', ?_⟩
  cases r with
  | Ok => simpa only [full.HitPost, ht] using hr
  | Err e =>
    cases e with
    | Pending => simpa only [ht] using hr
    | Parse e => cases e <;> simpa only [full.FailurePost, ht] using hr

theorem parse_choice_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (first second : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_choice src s q first second ⦃ r out => ChoicePost (specSource src) s r out
      (Initial.run Full.stage (specSource src) q.depth.val (rule.decode first) ctx q.pos.val)
      (Initial.run Full.stage (specSource src) q.depth.val (rule.decode second) ctx q.pos.val) ⦄ := by
  unfold parse_choice
  step with parse_optional_spec src s q first ctx hm hc h h32 as ⟨r, t, hp⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Std.bind_ok, WP.spec_ok]
    exact choice_err _ hp.1 hp.2
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases x with
    | some p =>
      obtain ⟨ext, v, stop, tr, hit, rel, tokens⟩ := hp
      simp only [WP.spec_ok, hit]
      exact ⟨ext, v, stop, tr, rfl, rel, tokens⟩
    | none =>
      obtain ⟨ext, ht, miss⟩ := hp
      rw [miss]
      apply WP.spec_mono (parse_rule_spec src t q second ctx
        (by rw [ext.1, hm]) hc ext.2.1 h32)
      rintro ⟨r, out⟩ post
      exact retry ext ht post

end seedbed_typescript.parser.dispatch
