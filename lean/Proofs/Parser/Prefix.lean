import Proofs.Parser.Memoised
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def prefixFn (k : token.TokenKind) (mk : tree.NodeId → tree.NodeKind) (fN : RuleFn) : RuleFn :=
  fun src s pos b => do
  let bb ← parser.«at» s pos k
  if bb
  then
    let i ← pos + 1#usize
    let (r, s1) ← fN src s i b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let r1 ← no_match tree.NodeId
        ok (r1, s1)
      | some value => action.finish s1 (mk value.value) pos value.«end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r1, s1)
  else
    let r ← no_match tree.NodeId
    ok (r, s)

def PrefixKind (k : token.TokenKind) : Prop := k = .Star ∨ k = .KwNot ∨ k = .KwAwait ∨ k = .DoubleStar

theorem kind_iff_prefix (k k' : token.TokenKind) (hk' : PrefixKind k') :
    k.read_discriminant = k'.read_discriminant ↔ k = k' := by
  rcases hk' with rfl | rfl | rfl | rfl <;> cases k <;> simp [token.TokenKind.read_discriminant]

theorem PrefixKind.ne_eof {k : token.TokenKind} (hk : PrefixKind k) : k ≠ .EndOfFile := by
  rcases hk with rfl | rfl | rfl | rfl <;> simp

theorem at_prefix_spec (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : PrefixKind k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq,
      kind_iff_prefix _ _ hk]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

def ExtraKind (k : token.TokenKind) : Prop := k = .DoubleStar ∨ k = .KwIf ∨ k = .KwElse

theorem kind_iff_extra (k k' : token.TokenKind) (hk' : ExtraKind k') :
    k.read_discriminant = k'.read_discriminant ↔ k = k' := by
  rcases hk' with rfl | rfl | rfl <;> cases k <;> simp [token.TokenKind.read_discriminant]

theorem ExtraKind.ne_eof {k : token.TokenKind} (hk : ExtraKind k) : k ≠ .EndOfFile := by
  rcases hk with rfl | rfl | rfl <;> simp

theorem at_extra_spec (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : ExtraKind k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq,
      kind_iff_extra _ _ hk]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

theorem prefix_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (k : token.TokenKind) (mk : tree.NodeId → tree.NodeKind)
    (mkS : Spec.Node → Spec.Span → Spec.Node) (pos y : Usize) (f : Nat) (hk : PrefixKind k)
    (hmk : ∀ (l : View) (id operand : tree.NodeId) (range : text.TextRange) (v : Spec.Node),
      id.val = l.nodes.length → Means l operand v →
      Means (l.push ⟨mk operand, range⟩) id (mkS v (specSpan range)))
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.tok pos.val, .val (.node v)])) = .node (mkS v (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit R seeds pos.val) (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (prefixFn k mk fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k N)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold prefixFn
  step with at_prefix_spec s pos k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    step as ⟨i1, hi1⟩
    step with hT seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
      (by rw [hi1]; exact next_lt_at he ht hlt hkk hk.ne_eof) hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi1] at g6
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k N)) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) N).bind
          (tailRes (fun tr => .seq [.tok pos.val, tr])) :=
      funext (fun n => preAlt_yes st _ _ pos.val n k N hk')
    have hA := agree_tail (k := fun tr => .seq [.tok pos.val, tr]) (Q' := fun _ _ => True)
      (agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ g6) (Q := fun _ _ => True) (fun _ _ _ => trivial))
      (fun _ _ _ => trivial)
    rw [← hF] at hA
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases err <;> exact hA
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
      | some operand =>
        simp only []
        have hlt2 : pos.val < operand.«end».val := by have := g3.1; scalar_tac
        step with finish_range toks s1 (mk operand.value) pos operand.«end» g1 hr hlt2 g3.2.1 as
          ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · obtain ⟨v, hsa, hmv⟩ := g6
          obtain ⟨hs0, hs1, hs2⟩ := g4
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.tok pos.val, .val (.node v)], ?_,
            ⟨mkS v (Spec.extra (specToks toks) pos.val operand.«end».val), hact _ v, ?_⟩⟩
          · rw [hF]
            exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
          · rw [extra_range toks pos.val operand.«end».val hpl hel hs0 hs2, hn]
            exact hmk (viewOf s1) _ _ _ v hid hmv
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt_no st _ _ _ n k N
      (kindAt_of_not_at toks s pos.val k ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
