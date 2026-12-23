import Proofs.TypeScript.Parser.DriverAnnotation
import Proofs.TypeScript.Parser.DriverTypeCursor
import Proofs.TypeScript.Parser.DriverYieldLex
import Proofs.TypeScript.Parser.FullPrimitive
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_fallback

open Spec.TypeScript

private theorem valid_eq (k : token.TokenKind) :
    valid k = ok (Full.primaryValid (specTokenKind k)) := by
  obtain ⟨_, accepts, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .GenericType k)
  have test (b : token.TokenKind) : decide (specTokenKind k = specTokenKind b) =
      (specTokenKind k == specTokenKind b) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, beq_iff_eq]
  have neg (b : token.TokenKind) : (if specTokenKind k = specTokenKind b then false else true) =
      !(specTokenKind k == specTokenKind b) := by
    by_cases h : specTokenKind k = specTokenKind b <;> simp [h]
  simp only [valid, accepts, type_word.primitive_kind_eq, kind_eq, kind_ne, test, neg, Std.bind_ok]
  have disjunction (a b : Bool) : (if a then ok true else ok b) = ok (a || b) := by
    cases a <;> simp
  have primitive (a b c : Bool) : (if a then ok (b || c) else ok c) =
      ok ((a && b) || c) := by cases a <;> simp
  simp only [disjunction, primitive]
  have dotted (a : TokenKind) :
      (!(a == .kwVoid) && (Full.primitiveSelect a).isSome) =
        Full.dottedKeywords.any (fun x => x.token == a) := by cases a <;> rfl
  simp only [Full.primaryValid, Bool.or_assoc, show specTokenKind .KwVoid = .kwVoid by rfl, dotted]
  rfl

abbrev calls (src : Slice U8) (q : full.Request) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val

abbrev ordinaryReply (src : Slice U8) (q : full.Request) (ctx : Initial.Context) :=
  Full.ordinaryReference (specSource src) ctx q.pos.val (calls src q .type_reference ctx q.pos.val)

theorem ordinary_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    ordinary src s.mode q s.log.live ⦃ next => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (ordinaryReply src q ctx)) next s ⦄ := by
  unfold ordinary ordinaryReply Full.ordinaryReference
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, valid_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.primaryValid (specTokenKind x.kind)
    · simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    · simp only [↓reduceIte, WP.spec_ok]
      exact Delivers.cut_here h (ih.cursorNode .TypeReference rfl hm hc h)

def cursor (q : full.Request) : Option token.Token → Usize
  | none => q.pos
  | some dot => dot.span.stop

def head (s : full.Parser) (q : full.Request) (dot : Option token.Token) : Head :=
  ⟨q, s.log.live, cursor q dot, dot.isSome⟩

def recoverReply (src : Slice U8) (q : full.Request) (ctx : Initial.Context)
    (dot : Option token.Token) (attempt : Initial.Reply Full.Node) : Initial.Reply Full.Node :=
  let recovery := match dot with
    | none => attempt
    | some first => Full.recoveryDot ctx q.pos.val (specToken first) attempt
  Initial.choiceReply recovery (ordinaryReply src q ctx)

structure Ready (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (dot : Option token.Token) : Prop where
  mode : ctx.mode = specMode t.mode
  context : q.context = full.project ctx
  valid : s.log.Valid
  width : U32.max < Usize.max
  children : Children src q.depth.val
  ext : full.Extends s t
  tokens : t.log.tokens = s.log.tokens ++ dot.toList
  lo : q.pos.val ≤ (cursor q dot).val
  hi : (cursor q dot).val ≤ (specSource src).length

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {dot : Option token.Token}

theorem Ready.grow (a : Ready src s t q ctx dot) (more : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : Ready src s u q ctx dot :=
  ⟨a.mode.trans (congrArg specMode more.1.symm), a.context, a.valid, a.width,
    a.children, a.ext.trans more, same.trans a.tokens, a.lo, a.hi⟩

private theorem absent_spec (a : Ready src s t q ctx dot) (more : full.Extends t u)
    (stop : Usize) (tr : Initial.Derivation) (lo : q.pos.val ≤ stop.val)
    (hi : stop.val ≤ (specSource src).length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    absent u q stop ⦃ next out => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (.hit (Full.Node.missingType ctx q.pos.val) stop.val
        (({ tokens := dot.toList.map specToken } : Initial.Derivation).append tr))) next out ⦄ := by
  unfold absent
  apply WP.spec_bind (annotation.missing_spec (specSource src) u q ctx a.context more.2.1
    a.width (lo.trans hi))
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · erw [WP.spec_ok]
    exact Delivers.done ⟨(a.ext.trans more).trans grow, Or.inl size⟩
  erw [WP.spec_ok]
  apply Delivers.done
  refine ⟨(a.ext.trans more).trans grow, _, _, _, rfl, Or.inr ⟨⟨p, stop, rfl,
    rfl, rfl, built.2⟩, Nat.le_refl _, lo, hi⟩, ?_⟩
  simp [same, tokens, a.tokens, Initial.Derivation.append]

theorem Ready.success (a : Ready src s t q ctx dot) (more : full.Extends t u)
    (stop : Usize) (tr : Initial.Derivation) (lo : (cursor q dot).val ≤ stop.val)
    (hi : stop.val ≤ (specSource src).length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    absent u q stop ⦃ next out => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (recoverReply src q ctx dot
        (.hit (Full.Node.missingType ctx q.pos.val) stop.val tr))) next out ⦄ := by
  have go := absent_spec a more stop tr (a.lo.trans lo) hi tokens
  cases dot <;> exact go

theorem Ready.done {x : token.Token} (a : Ready src s t q ctx (some x)) :
    absent t q x.span.stop ⦃ next out => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (recoverReply src q ctx (some x) (.fail .miss))) next out ⦄ := by
  exact absent_spec a (.refl a.ext.2.1) x.span.stop {} a.lo a.hi (by simp)

theorem Ready.decline (a : Ready src s t q ctx none) :
    (do let next ← ordinary src t.mode q s.log.live; ok (next, t)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
        (recoverReply src q ctx none (.fail .miss))) next u ⦄ := by
  have same : t.log.tokens = s.log.tokens := by simpa using a.tokens
  have live : t.log.live = s.log.live := by
    apply UScalar.eq_of_val_eq
    rw [← trace.Trace.tokens_length a.ext.2.1, ← trace.Trace.tokens_length a.valid, same]
  rw [← live]
  apply WP.spec_bind (ordinary_spec src t q ctx a.mode a.context a.ext.2.1 a.children)
  intro next go
  rw [WP.spec_ok]
  exact go.mono fun _ _ result => dispatch.StagePost.retry a.ext same result

end seedbed_typescript.parser.driver.type_fallback
