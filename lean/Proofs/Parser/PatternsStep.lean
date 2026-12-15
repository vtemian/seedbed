import Proofs.Parser.PatternsEq
import Proofs.Parser.StarNamedExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem patterns_body (st : Spec.Stubs) : (Spec.grammar st).body .patterns =
    .choice ([passAlt .open_sequence_pattern] ++ [passAlt .pattern]) := rfl

theorem patterns_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .patterns = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem patternsActionSeq (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .patterns p q (.alt 0 (.seq [.val (.nodes ns)])) =
      .node (.matchSequence ns (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.patternsAction]

theorem patterns_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .patterns seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hr : Room toks)
    (hO : ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern x)
    (hOS : OpenSeqSolid toks src st x) :
    AltSpec st toks src seeds pos patternsSeqBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .open_sequence_pattern)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .patterns pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hfit' : SeedsFit .open_sequence_pattern seeds pos.val := SeedsFit.lower hfit (by decide)
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .open_sequence_pattern)) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
          .open_sequence_pattern).bind (kont st (specSrc src) (specToks toks) n [] []) := by
    funext n
    show SQ st _ _ n [.ref .open_sequence_pattern] [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold patternsSeqBody
  step with WP.spec_and
    (hO seeds s pos he hfit' hg hp hml hm hms)
    (hOS seeds s pos he hfit' hg hp hml hm hms)
    as ⟨r1, s1, h1, hsol⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, trivial, trivial, lc_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some inner =>
      simp only []
      obtain ⟨vs, hsa, hmv⟩ := g6
      obtain ⟨h31, h32, h33, h34⟩ := g3
      obtain ⟨hs0, hs1, hs2⟩ := hsol
      have hlt : pos.val < inner.«end».val :=
        specAns_adv st _ _ .open_sequence_pattern pos.val _ _ (by decide)
          (by simp [specToks]; scalar_tac) hsa
      step with patterns_tail_spec toks hr s1 inner.value pos inner.«end» g1 hp hlt hs1 vs hmv
        as ⟨r2, s2, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
      · refine ⟨f1, g2.trans f2, ⟨h31, h32, hid⟩, ⟨hs0, hs1, hs2⟩,
          ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
          .seq [.val (.nodes vs)], ?_, ?_⟩
        · exact lc_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by simp [SQ_nil])
        · refine ⟨_, patternsActionSeq st _ _ _ _, ?_⟩
          rw [extra_range toks pos.val inner.«end».val hp hs1 hs0 hs2]
          exact hmean

theorem patterns_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hO : ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern x)
    (hOS : OpenSeqSolid toks src st x)
    (hP : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    RawSpec st toks src .patterns patternsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold patternsBody
  refine raw_of_alt st toks src seeds .patterns _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x patternsSeqBody _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .open_sequence_pattern))
      (patterns_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hO hOS)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .patterns .pattern 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.patternsAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hP)))
  rw [chain_run st _ _ .patterns pos.val [passAlt .open_sequence_pattern]
    (passAlt .pattern) (patterns_not_leftRec st) (patterns_body st) n]
  rfl

theorem parse_patterns_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hO : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern c)
    (hOS : ∀ c, c.val + 1 = b.val → OpenSeqSolid toks src st c)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .pattern pattern.parse_pattern c) :
    RuleSpec st toks src .patterns pattern.parse_patterns b := by
  rw [parse_patterns_eq]
  exact desc_rule_step st toks src .patterns patternsBody b
    (fun c hc => patterns_raw_step st toks src hr c (hO c hc) (hOS c hc) (hP c hc))

end seedbed_python.parser
