import Proofs.Parser.StarAtom
import Proofs.Parser.StarExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem starredStore_means (l : View) (id operand : tree.NodeId) (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l operand v) :
    Means (l.push ⟨.Expr (.Starred operand .Store), range⟩) id (.starred v .Store (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Expr (.Starred operand .Store), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k operand = some v from
    meaning_le (View.Sub.push l _) k operand v hk]
  rfl

def starredFn : RuleFn := fun src state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Star
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Star
    if b1
    then
      let r ← no_match tree.NodeId
      ok (r, state)
    else
      let (r, state1) ← target.parse_star_target src state i budget
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none =>
          let r1 ← no_match tree.NodeId
          ok (r1, state1)
        | some value =>
          action.finish state1 (tree.NodeKind.Expr (tree.Expr.Starred value.value tree.ExprContext.Store))
            pos value.«end»
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r1, state1)
  else
    let r ← no_match tree.NodeId
    ok (r, state)

def starredAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Star, .seq [.notAhead (.tok .Star), .ref .star_target]]

theorem starredAlt_no (p n : Nat) (hk : Spec.kindAt toks p ≠ some .Star) :
    cx st src toks p n starredAlt = some .fail := by
  simp [cx, starredAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, Spec.Peg.isCut]

theorem starredAlt_two (p n : Nat) (hk : Spec.kindAt toks p = some .Star)
    (hk2 : Spec.kindAt toks (p + 1) = some .Star) :
    cx st src toks p n starredAlt = some .fail := by
  simp [cx, starredAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, hk2, Spec.notAheadRes, Spec.Peg.isCut]

theorem starredAlt_yes (p n : Nat) (hk : Spec.kindAt toks p = some .Star)
    (hk2 : Spec.kindAt toks (p + 1) ≠ some .Star) :
    cx st src toks p n starredAlt =
      (Spec.run (Spec.grammar st) src toks n [] (p + 1) .star_target).bind
        (tailRes (fun tr => .seq [.tok p, .seq [.empty, tr]])) := by
  simp [cx, starredAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, hk2, Spec.notAheadRes, Spec.Peg.isCut,
    Option.bind_assoc]
  congr 1
  funext res
  cases res <;> simp [tailRes]

theorem starredAction (st : Spec.Stubs) (toks : List Spec.Tok) (p q a : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .star_target p q
      (.alt 0 (.seq [.tok a, .seq [.empty, .val (.node v)]])) =
      .node (.starred v .Store (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starTargetAction]

theorem starred_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hfit : SeedsFit .star_target seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src .star_target target.parse_star_target y) :
    AltSpec st toks src seeds pos starredFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n starredAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_target pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold starredFn
  step with at_prefix_spec s pos .Star (Or.inl rfl) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Star ht hlt hkk
    step as ⟨i1, hi1⟩
    step with at_prefix_spec s i1 .Star (Or.inl rfl) as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt2, hkk2⟩ := hb1.mp hb1t
      have hk2 := kindAt_of_at toks s i1.val .Star ht hlt2 hkk2
      rw [hi1] at hk2
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => starredAlt_two pos.val n hk' hk2)⟩
    · rename_i hb1f
      have hk2 := kindAt_of_not_at toks s i1.val .Star ht (fun h => hb1f (hb1.mpr h))
      rw [hi1] at hk2
      have hnext := next_lt_at he ht hlt hkk (by simp)
      step with hT seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
        (by rw [hi1]; exact hnext) hml hm hms as ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      rw [hi1] at g6
      have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n starredAlt) =
          fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) .star_target).bind
            (tailRes (fun tr => .seq [.tok pos.val, .seq [.empty, tr]])) :=
        funext (fun n => starredAlt_yes pos.val n hk' hk2)
      have hA := agree_tail (k := fun tr => .seq [.tok pos.val, .seq [.empty, tr]]) (Q' := fun _ _ => True)
        (agree_of_agrees (agrees_fuel_le st _ _ .star_target _ _ hf _ g6) (Q := fun _ _ => True)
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
          step with finish_range toks s1 (.Expr (.Starred operand.value .Store)) pos operand.«end» g1 hr hlt2
            g3.2.1 as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
          · obtain ⟨v, hsa, hmv⟩ := g6
            obtain ⟨hs0, hs1, hs2⟩ := g4
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
              ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .seq [.empty, .val (.node v)]], ?_,
              ⟨.starred v .Store (Spec.extra (specToks toks) pos.val operand.«end».val),
                starredAction st _ _ _ _ _, ?_⟩⟩
            · rw [hF]
              exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
            · rw [extra_range toks pos.val operand.«end».val hpl hel hs0 hs2, hn]
              exact starredStore_means (viewOf s1) _ _ _ v hid hmv
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => starredAlt_no pos.val n
      (kindAt_of_not_at toks s pos.val .Star ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
