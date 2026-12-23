import Proofs.TypeScript.Parser.DriverForInitial
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : Slice U8} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {kw : Token} {aw : Option Full.Node} {mod : Option text.Span}

private theorem opening_spec (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) (awaited : full.loopAwait (.ofContext ctx) mod = aw) :
    opening src t lead mod ⦃ next out => ForGoal src s lead ctx pos first
      (Full.forOpening (specSource src) ctx (read src lead) kw aw lead.q.pos.val) next out ⦄ := by
  rw [opening, Full.forOpening]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .LeftParen .Required ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftParen = .leftParen by rfl] at post
  cases r with
  | Err err =>
    cases err <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨h.ext.trans more, post⟩
    all_goals
      refine ⟨h.ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    simp only [ForGoal, HeadResult, hit, Full.import_bind_hit, Full.prependReply_append, advance_eq, Std.bind_ok]
    apply WP.spec_bind (initial_spec pos ready start awaited)
    intro step delivered
    rw [WP.spec_ok]
    exact delivered

private theorem modifier_spec (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) :
    modifier src t lead ⦃ next out => ForGoal src s lead ctx pos first
      (Initial.bindReply (Full.forModifier (specSource src) ctx lead.q.pos.val)
        (Full.forOpening (specSource src) ctx (read src lead) kw)) next out ⦄ := by
  rw [modifier, Full.forModifier]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .KwAwait (.Word lead.q.context)
    ctx h.mode h.ext.2.1 h.context)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwAwait = .kwAwait by rfl] at post
  cases r with
  | Err err =>
    cases err
    case Miss =>
      rw [post.2]
      change opening src u lead none ⦃ next out => ForGoal src s lead ctx pos first
        (Initial.bindReply (.hit none lead.q.pos.val {})
          (Full.forOpening (specSource src) ctx (read src lead) kw)) next out ⦄
      rw [Initial.bindReply_pure]
      exact opening_spec pos (stay h more post.1) start rfl
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨h.ext.trans more, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨word, _, tr, hit, ⟨eq, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := tr) seen
    have atWord : Full.forModifier (specSource src) ctx lead.q.pos.val =
        .hit (full.loopAwait (Full.Flags.ofContext ctx) (some span)) span.stop.val tr := by
      rw [Full.forModifier, hit]
      simp [eq, Initial.bindReply, Initial.optReply, Initial.Derivation.append, full.loopAwait]
      rfl
    unfold Full.forModifier at atWord
    simp only [ForGoal, HeadResult, atWord, Full.import_bind_hit, Full.prependReply_append,
      advance_eq, Std.bind_ok]
    exact opening_spec pos ready start rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .for_statement ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_for_statement _ rfl, Full.forHeadReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwFor (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwFor = .kwFor by rfl] at post
  cases r with
  | Err err =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    let lead : branch.Lead := ⟨{q with pos := span.stop}, span.start, s.log.live⟩
    have ready : Ready src s t lead ctx tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, seen, low, high⟩
    rw [hit, Full.import_bind_hit]
    exact modifier_spec q.pos.val ready (congrArg Span.start hs)

end seedbed_typescript.parser.driver.for_loop
