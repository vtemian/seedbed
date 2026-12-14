import Proofs.Parser.Prefix
import Proofs.Parser.PairLeaf
import Proofs.Parser.Raise
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem yield_from_means (l : View) (id operand : tree.NodeId) (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l operand v) :
    Means (l.push ⟨.Expr (.YieldFrom operand), range⟩) id (.ext "YieldFrom" [v] (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Expr (.YieldFrom operand), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k operand = some v from
    meaning_le (View.Sub.push l _) k operand v hk]
  rfl

theorem yield_means (l : View) (id : tree.NodeId) (value : Option tree.NodeId) (vv : Option Spec.Node)
    (range : text.TextRange) (k : Nat) (hid : id.val = l.nodes.length)
    (h : value.mapM (meaning l k) = some vv) :
    Means (l.push ⟨.Expr (.Yield value), range⟩) id (.ext "Yield" vv.toList (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have h' : value.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Yield value), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vv :=
    optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.Yield value), range⟩) k a) value vv h
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h']
  rfl

theorem yield_means_none (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Expr (.Yield none), range⟩) id (.ext "Yield" [] (specSpan range)) :=
  yield_means l id none none range 0 hid rfl

theorem yield_means_some (l : View) (id e : tree.NodeId) (range : text.TextRange) (ev : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l e ev) :
    Means (l.push ⟨.Expr (.Yield (some e)), range⟩) id (.ext "Yield" [ev] (specSpan range)) := by
  obtain ⟨k, hk⟩ := h
  exact yield_means l id (some e) (some ev) range k hid (by simp [hk])

def yieldAlt1 : Spec.Peg Spec.Rule := .seq [.tok .KwYield, .opt (.ref .star_expressions)]

def yieldOptK (p : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => some (.ok (.seq [.tok p, .opt (some t)]) q)
  | .fail => some (.ok (.seq [.tok p, .opt none]) (p + 1))
  | .cutFail => some (.ok (.seq [.tok p, .opt none]) (p + 1))
  | .error => some .error

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem yield1_yes (p n : Nat) (hk : Spec.kindAt toks p = some .KwYield) :
    cx st src toks p n yieldAlt1 =
      (Spec.run (Spec.grammar st) src toks n [] (p + 1) .star_expressions).bind (yieldOptK p) := by
  simp only [cx, yieldAlt1, Spec.exec, Spec.execSeq, Spec.seedFor, hk, ↓reduceIte, Spec.Peg.isCut]
  simp only [Option.bind_some]
  cases hr : Spec.run (Spec.grammar st) src toks n [] (p + 1) Spec.Rule.star_expressions with
  | none => rfl
  | some res => cases res <;> simp [yieldOptK, Spec.optRes]

theorem yield1_no (p n : Nat) (hk : Spec.kindAt toks p ≠ some .KwYield) :
    cx st src toks p n yieldAlt1 = some .fail := by
  simp [cx, yieldAlt1, Spec.exec, Spec.execSeq, hk, Spec.Peg.isCut]

end

theorem yield_expr_body (st : Spec.Stubs) : (Spec.grammar st).body .yield_expr =
    .choice ([preAlt2 .KwYield .KwFrom .expression] ++ [yieldAlt1]) := rfl

theorem yield_expr_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .yield_expr = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem yield_expr_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q t u a, (Spec.grammar st).action src toks .yield_expr p q
      (.alt 0 (.seq [.tok t, .tok u, .val (.node a)])) =
        .node (.ext "YieldFrom" [a] (Spec.extra toks p q))) ∧
    (∀ p q t, (Spec.grammar st).action src toks .yield_expr p q (.alt 1 (.seq [.tok t, .opt none])) =
        .node (.ext "Yield" [] (Spec.extra toks p q))) ∧
    (∀ p q t a, (Spec.grammar st).action src toks .yield_expr p q
      (.alt 1 (.seq [.tok t, .opt (some (.val (.node a)))])) =
        .node (.ext "Yield" [a] (Spec.extra toks p q))) := by
  refine ⟨fun p q t u a => ?_, fun p q t => ?_, fun p q t a => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.yieldExprAction]

theorem yield_from_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .yield_expr seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos expression.yield_from y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt2 .KwYield .KwFrom .expression)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .yield_expr pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold expression.yield_from
  step with at_kind_spec s pos .KwYield (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwYield ht hlt hkk
    step as ⟨i1, hi1⟩
    step with at_kind_spec s i1 .KwFrom (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨bb1, hbb1⟩
    split
    · rename_i hb1
      obtain ⟨hlt1, hkk1⟩ := hbb1.mp hb1
      have hk1 := kindAt_of_at toks s i1.val .KwFrom ht hlt1 hkk1
      have hnx := next_lt_at he ht hlt1 hkk1 (by simp)
      rw [hi1] at hk1
      step as ⟨i2, hi2⟩
      step with hE seeds s i2 he (SeedsFit.later hfit (by scalar_tac)) hg (by scalar_tac) hml hm hms as
        ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt2 .KwYield .KwFrom .expression)) =
          fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 2)
            .expression).bind (tailRes (fun tr => .seq [.tok pos.val, .tok (pos.val + 1), tr])) :=
        funext (fun n => preAlt2_yes st _ _ pos.val n .KwYield .KwFrom .expression hk' hk1)
      have hi2' : i2.val = pos.val + 2 := by scalar_tac
      rw [hi2'] at g6
      have hA := agree_tail (k := fun tr => .seq [.tok pos.val, .tok (pos.val + 1), tr]) (Q' := fun _ _ => True)
        (agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True)
          (fun _ _ _ => trivial)) (fun _ _ _ => trivial)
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
          step with finish_range toks s1 (.Expr (.YieldFrom operand.value)) pos operand.«end» g1 hr hlt2 g3.2.1 as
            ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
          · obtain ⟨v, hsa, hmv⟩ := g6
            obtain ⟨hs0, hs1, hs2⟩ := g4
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
              ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)], ?_,
              ⟨.ext "YieldFrom" [v] (Spec.extra (specToks toks) pos.val operand.«end».val),
                (yield_expr_actions st _).1 _ _ _ _ _, ?_⟩⟩
            · rw [hF]
              exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
            · rw [extra_range toks pos.val operand.«end».val hpl hel hs0 hs2, hn]
              exact yield_from_means (viewOf s1) _ _ _ v hid hmv
    · rename_i hb1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt2_no2 st _ _
        pos.val n .KwYield .KwFrom .expression hk' ?_)⟩
      rw [← hi1]
      exact kindAt_of_not_at toks s i1.val .KwFrom ht (fun h => hb1 (hbb1.mpr h))
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt2_no1 st _ _ pos.val n
      .KwYield .KwFrom .expression (kindAt_of_not_at toks s pos.val .KwYield ht (fun h => hb (hbb.mpr h))))⟩

theorem yield_value_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .yield_expr seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hS : RuleSpec st toks src .star_expressions expression.parse_star_expressions y) :
    AltSpec st toks src seeds pos expression.yield_value y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n yieldAlt1) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .yield_expr pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold expression.yield_value
  step with at_kind_spec s pos .KwYield (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwYield ht hlt hkk
    have hnx := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i1, hi1⟩
    step with hS seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by scalar_tac) hml hm hms as
      ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n yieldAlt1) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .star_expressions).bind (yieldOptK pos.val) :=
      funext (fun n => yield1_yes st _ _ pos.val n hk')
    have hi1' : i1.val = pos.val + 1 := by scalar_tac
    rw [hi1'] at g6
    have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_expressions _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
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
        rw [hF]
        cases err with
        | InvalidSyntax o => exact eventually_bind hAA (eventually_const (fun _ => rfl))
        | TooDeep o =>
          have h0 : Spec.run (Spec.grammar st) (specSrc src) (specToks s.tokens) f [] (pos.val + 1)
            .star_expressions = none := hAA
          simp only [Agree, resErr, h0, Option.bind_none]
        | TooLarge => exact hAA
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step with finish_range toks s1 (.Expr (.Yield none)) pos i1 g1 hr (by scalar_tac) (by scalar_tac) as
          ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · have hkk' : (toks.val[pos.val]'(by rw [← ht]; exact hlt)).kind = .KwYield := by
            subst ht; exact hkk
          have hs0 : 0 < i1.val := by scalar_tac
          have hs1 : i1.val - 1 < toks.val.length := by scalar_tac
          have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
            have e : i1.val - 1 = pos.val := by scalar_tac
            simp only [e, hkk', Spec.isLayoutKind]
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.tok pos.val, .opt none], ?_,
            ⟨.ext "Yield" [] (Spec.extra (specToks toks) pos.val i1.val),
              (yield_expr_actions st _).2.1 _ _ _, ?_⟩⟩
          · rw [hF]
            exact eventually_bind hAA (eventually_const (fun _ => by simp [yieldOptK, hi1']))
          · rw [extra_range toks pos.val i1.val hpl hel hs0 hs2, hn]
            exact yield_means_none (viewOf s1) _ _ hid
      | some hit =>
        simp only []
        have hlt2 : pos.val < hit.«end».val := by have := g3.1; scalar_tac
        step with finish_range toks s1 (.Expr (.Yield (some hit.value))) pos hit.«end» g1 hr hlt2 g3.2.1 as
          ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · obtain ⟨v, hsa, hmv⟩ := g6
          obtain ⟨hs0, hs1, hs2⟩ := g4
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.tok pos.val, .opt (some (.val (.node v)))], ?_,
            ⟨.ext "Yield" [v] (Spec.extra (specToks toks) pos.val hit.«end».val),
              (yield_expr_actions st _).2.2 _ _ _ _, ?_⟩⟩
          · rw [hF]
            exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
          · rw [extra_range toks pos.val hit.«end».val hpl hel hs0 hs2, hn]
            exact yield_means_some (viewOf s1) _ _ _ v hid hmv
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => yield1_no st _ _ pos.val n
      (kindAt_of_not_at toks s pos.val .KwYield ht (fun h => hb (hbb.mpr h))))⟩

def yieldBody : RuleFn := orElse expression.yield_from expression.yield_value

theorem parse_yield_expr_eq : expression.parse_yield_expr = viaDescend yieldBody := by
  funext src s pos x
  unfold expression.parse_yield_expr viaDescend yieldBody orElse
  rfl

theorem yield_expr_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hS : RuleSpec st toks src .star_expressions expression.parse_star_expressions x) :
    RawSpec st toks src .yield_expr yieldBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold yieldBody
  refine raw_of_alt st toks src seeds .yield_expr _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x expression.yield_from _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (preAlt2 .KwYield .KwFrom .expression))
      (yield_from_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hE)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (yield_value_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hS)))
  rw [chain_run st _ _ .yield_expr pos.val [preAlt2 .KwYield .KwFrom .expression] yieldAlt1
    (yield_expr_not_leftRec st) (yield_expr_body st) n]
  rfl

theorem parse_yield_expr_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_expressions expression.parse_star_expressions c) :
    RuleSpec st toks src .yield_expr expression.parse_yield_expr b := by
  rw [parse_yield_expr_eq]
  exact desc_rule_step st toks src .yield_expr yieldBody b
    (fun c hc => yield_expr_raw_step st toks src hr c (hE c hc) (hS c hc))

end seedbed_python.parser
