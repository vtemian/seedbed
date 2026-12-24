import Proofs.TypeScript.Parser.DriverMemberTail
import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.LeftHeadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member

open Spec.TypeScript

private def Choice.target : Choice → rule.NodeRule
  | .Super => .SuperExpression
  | .Import => .ImportHead
  | .Meta => .MetaProperty
  | .Primary => .PrimaryExpression

private def Choice.label : Choice → String
  | .Super => "super"
  | .Import => "import"
  | .Meta => "import_meta"
  | .Primary => "primary"

private def Choice.entry (c : Choice) (src : Slice U8) (head : Head) (ctx : Initial.Context) :
    Initial.Reply Full.Node :=
  Initial.markReply head.owner.site.rule c.label head.inner.pos.val
    (nodeRun (specSource src) head.inner.depth.val c.target ctx head.inner.pos.val)

private abbrev Head.post (head : Head) (src : Slice U8) (s : full.Parser) (ctx : Initial.Context)
    (first : Initial.Reply Full.Node) : Post :=
  nodePost src s (Full.accessReply (specSource src) ctx head.owner.site
    (Initial.run (Full.incremental Full.driverRules) (specSource src) head.inner.depth.val) first)

private theorem candidate_eq (head : Head) (c : Choice) :
    candidate head c = ok (.Call (.Node c.target) head.inner (.Members (.Head head c))) := by
  cases c <;> rfl

private theorem resume_error (src : Slice U8) (t : full.Parser) (head : Head) (c : Choice)
    (e : dispatch.StageError) (keep : (.Err e : Reply) ≠ .Err (.Parse .Miss)) :
    resume src t (.Members (.Head head c)) (.Err e) = ok (.Done (.Err e), t) := by
  cases e with
  | Pending => rfl
  | Parse why => cases why <;> first | rfl | exact False.elim (keep rfl)

private theorem candidate_spec (src : Slice U8) (s t : full.Parser) (head : Head) (c : Choice)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : head.inner.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.inner.depth.val)
    (saved : head.saved = s.log.live) (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens)
    (rest : Initial.Reply Full.Node)
    (next : ∀ u : full.Parser, full.Extends s u → u.log.tokens = s.log.tokens →
      member.retry src u.mode head c ⦃ step => Delivers src (head.inner.depth.val + 1)
        (head.post src s ctx rest) step u ⦄) :
    candidate head c ⦃ step => Delivers src (head.inner.depth.val + 1)
      (head.post src s ctx (Initial.choiceReply (c.entry src head ctx) rest)) step t ⦄ := by
  rw [candidate_eq, WP.spec_ok]
  have mode := hm.trans (congrArg specMode ext.1.symm)
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.node c.target (by cases c <;> rfl) mode hc ext.2.1)
  intro v u answer
  have post := dispatch.StagePost.retry ext ht answer
  unfold Head.post Choice.entry
  by_cases miss : v = .Err (.Parse .Miss)
  · subst v
    obtain ⟨more, kept, fail⟩ := post
    have eq : resume src u (.Members (.Head head c)) (.Err (.Parse .Miss)) =
        (do let step ← member.retry src u.mode head c; ok (step, u)) := rfl
    rw [eq]
    apply WP.spec_bind (next u more kept)
    intro step done
    rw [WP.spec_ok, fail]
    exact done
  have reply := (post.tagged head.owner.site.rule c.label head.inner.pos.val).keep miss rest
  cases v with
  | Err err =>
    rw [resume_error src u head c err miss, WP.spec_ok]
    apply Delivers.done
    obtain ⟨more, result⟩ := reply
    refine ⟨more, ?_⟩
    cases err with
    | Pending d => exact ⟨result.1, Full.accessReply_fail result.2⟩
    | Parse e =>
      cases e
      case Miss => exact False.elim (miss rfl)
      case TooLarge => exact result
      all_goals exact Full.accessReply_fail result
  | Ok x =>
    obtain ⟨more, a, stop, first, hit, ⟨left, rfl, rel⟩, tokens⟩ := reply
    obtain ⟨rfl, span, means⟩ := rel
    rw [Full.accessReply_hit hit]
    exact tail_spec src s u head ctx left a first h h32 ih hm hc saved more
      ⟨rfl, span, means⟩ tokens

private theorem choice_end (a : Initial.Reply Full.Node) :
    Initial.choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem primary_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : head.inner.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.inner.depth.val)
    (saved : head.saved = s.log.live) (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens) :
    candidate head .Primary ⦃ step => Delivers src (head.inner.depth.val + 1)
      (head.post src s ctx (Choice.Primary.entry src head ctx)) step t ⦄ := by
  rw [← choice_end (Choice.Primary.entry src head ctx)]
  refine candidate_spec src s t head .Primary ctx hm hc h h32 ih saved ext ht (.fail .miss) ?_
  intro u more kept
  simp only [member.retry, failed, WP.spec_ok]
  exact Delivers.done ⟨more, kept, rfl⟩

private theorem import_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens) :
    member.retry src t.mode ⟨.Left, s.log.live, q⟩ .Import ⦃ step =>
      Delivers src (q.depth.val + 1) (Head.post ⟨.Left, s.log.live, q⟩ src s ctx
        (Initial.choiceReply (Full.leftImport (specSource src)
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val) ctx q.pos.val)
          (Choice.Primary.entry src ⟨.Left, s.log.live, q⟩ ctx))) step t ⦄ := by
  let head : Head := ⟨.Left, s.log.live, q⟩
  have mode := hm.trans (congrArg specMode ext.1.symm)
  unfold member.retry Full.leftImport
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwImport = .kwImport by rfl]
    by_cases key : specTokenKind x.kind = .kwImport
    · simp only [ite_eq_left key]
      refine candidate_spec src s t head .Meta ctx hm hc h h32 ih rfl ext ht
        (Choice.Primary.entry src head ctx) ?_
      intro u more kept
      exact primary_spec src s u head ctx hm hc h h32 ih rfl more kept
    · simp only [ite_eq_right key]
      exact primary_spec src s t head ctx hm hc h h32 ih rfl ext ht

private theorem pair_start {src : Slice U8} {s : full.Parser} {q : full.Request} {owner : Owner}
    {Q : Post}
    (step : start s q owner ⦃ next => Delivers src (q.depth.val + 1) Q next s ⦄) :
    (do let next ← start s q owner; ok (next, s)) ⦃ next t =>
      Delivers src (q.depth.val + 1) Q next t ⦄ := by
  apply WP.spec_bind step
  intro next result
  rw [WP.spec_ok]
  exact result

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (owner : Owner)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start s q owner; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (fun v out => dispatch.StagePost (EntryRel (specSource src) q.pos.val owner.site.rule) s v out
        (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
          owner.site.rule ctx q.pos.val)) next t ⦄ := by
  apply pair_start
  cases owner with
  | Member =>
    let head : Head := ⟨.Member, s.log.live, q⟩
    simp only [start, trace.Trace.checkpoint, Std.bind_ok]
    change candidate head .Primary ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .member_expression ctx q.pos.val)) next s ⦄
    rw [Full.run_incremental_member_expression _ rfl]
    exact primary_spec src s s head ctx hm hc h h32 ih rfl (.refl h) rfl
  | Left =>
    let head : Head := ⟨.Left, s.log.live, q⟩
    simp only [start, trace.Trace.checkpoint, Std.bind_ok]
    change candidate head .Super ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .left_hand_side ctx q.pos.val)) next s ⦄
    rw [Full.run_incremental_left_hand_side _ rfl, Full.eval_leftHead, Full.leftInitial]
    refine candidate_spec src s s head .Super ctx hm hc h h32 ih rfl (.refl h) rfl _ ?_
    intro t ext ht
    rw [member.retry]
    refine candidate_spec src s t head .Import ctx hm hc h h32 ih rfl ext ht _ ?_
    intro u more kept
    exact import_spec src s u q ctx hm hc h h32 ih more kept

end seedbed_typescript.parser.driver.member
