import Proofs.Parser.ImportDottedValue
import Proofs.Parser.StarNamedExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dasAlt : Spec.Peg Spec.Rule := .seq [.ref .dotted_name, asPeg]

def dottedAsBody : RuleFn := fun src state pos x => do
  let (r1, state1) ← import.parse_dotted_name src state pos x
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state1)
    | some nm =>
      let range ← parser.action.node_text_range state1 nm.value
      parser.import.alias_after state1 range pos nm.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (parser.Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_dotted_as_name_eq : import.parse_dotted_as_name = viaDescend dottedAsBody := by
  funext src s pos x
  unfold import.parse_dotted_as_name viaDescend dottedAsBody
  rfl

theorem dotted_as_name_body (st : Spec.Stubs) : (Spec.grammar st).body .dotted_as_name =
    .choice ([] ++ [dasAlt]) := rfl

theorem dotted_as_name_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .dotted_as_name = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem dotted_as_name_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q j k : Nat)
    (c : Spec.ExprContext) (nsp : Spec.Span) :
    (Spec.grammar st).action src toks .dotted_as_name p q
      (.alt 0 (.seq [.val (.node (.name c nsp)), .opt none])) =
      .node (.importAlias nsp none (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .dotted_as_name p q
      (.alt 0 (.seq [.val (.node (.name c nsp)), .opt (some (.seq [.tok j, .tok k]))])) =
      .node (.importAlias nsp (some (Spec.tokSpan toks k)) (Spec.extra toks p q)) := by
  constructor <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.dottedAsNameAction, Spec.asnameOf]

theorem cx_das (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p : Nat) :
    (fun n => cx st src toks p n dasAlt) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] p .dotted_name).bind (kont st src toks n [asPeg] []) := by
  funext n
  simp only [dasAlt]
  rw [cx_seq, SQ_ref]

theorem dotted_as_name_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .dotted_as_name seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hN : RuleSpec st toks src .dotted_name import.parse_dotted_name y) :
    AltSpec st toks src seeds pos dottedAsBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n dasAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dotted_as_name pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold dottedAsBody
  step with hN seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .dotted_name _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
  rw [cx_das]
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
      cases err with
      | InvalidSyntax o => exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        have h0 : Spec.run (Spec.grammar st) (specSrc src) (specToks s.tokens) f [] pos.val
          .dotted_name = none := hAA
        simp only [Agree, resErr, h0, Option.bind_none]
      | TooLarge => exact hAA
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨sp, rfl⟩ := dotted_name_specans_name st _ _ _ _ v hsa
      have hlt2 : pos.val < hit.«end».val :=
        specAns_adv st _ _ .dotted_name pos.val hit.«end».val _ (by decide)
          (by rw [specToks_length]; exact Nat.le_of_lt hp) hsa
      step with node_text_range_name hr.1 s1 hit.value sp .Load hmv as ⟨rg, hrg⟩
      step with alias_after_spec toks s1 rg pos hit.«end» g1 hr hlt2 g3.2.1 as ⟨r3, s3, hpost⟩
      obtain ⟨f1, f2, f3, f4⟩ := hpost
      obtain ⟨hs0, hs1, hs2⟩ := g4
      have hev := ev_run hsa
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1', h2', hn, hno⟩ | ⟨id, e, rfl, he2, hid, hk1, hk2, h3, h1', h2', hn⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
      · refine ⟨f1, g2.trans f2, ⟨g3.1, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
          .seq [.val (.node (.name .Load sp)), .opt none], ?_,
          ⟨.importAlias sp none (Spec.extra (specToks toks) pos.val hit.«end».val),
            (dotted_as_name_actions st _ _ _ 0 0 .Load sp).1, ?_⟩⟩
        · refine eventually_bind hev (eventually_const (fun n => ?_))
          simp only [kont, resOf, sq_as_no st _ _ n _ _ hno, List.cons_append, List.nil_append]
        · rw [extra_range toks pos.val hit.«end».val hp h2' hs0 hs2, hn, ← hrg]
          exact alias_means (viewOf s1) _ rg none _ hid
      · have hkn2 : (toks.val[hit.«end».val + 1]'h3).kind = .Name := kind_of_kindAt toks _ _ hk2 h3
        have hs2' : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false := by
          have e1 : e.val - 1 = hit.«end».val + 1 := by scalar_tac
          simp only [e1, hkn2, Spec.isLayoutKind]
        have hs0' : 0 < e.val := by scalar_tac
        refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨hs0', h2', hs2'⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
          .seq [.val (.node (.name .Load sp)),
            .opt (some (.seq [.tok hit.«end».val, .tok (hit.«end».val + 1)]))], ?_,
          ⟨.importAlias sp (some (Spec.tokSpan (specToks toks) (hit.«end».val + 1)))
            (Spec.extra (specToks toks) pos.val e.val),
            (dotted_as_name_actions st _ _ _ hit.«end».val (hit.«end».val + 1) .Load sp).2, ?_⟩⟩
        · refine eventually_bind hev (eventually_const (fun n => ?_))
          simp only [kont, resOf, sq_as_yes st _ _ n _ _ hk1 hk2, List.cons_append, List.nil_append, he2]
        · rw [extra_range toks pos.val e.val hp h2' hs0' hs2', hn, tokspan_eq toks _ h3, ← hrg]
          exact alias_means (viewOf s1) _ rg (some _) _ hid

theorem dotted_as_name_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .dotted_name import.parse_dotted_name x) :
    RawSpec st toks src .dotted_as_name dottedAsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .dotted_as_name _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (dotted_as_name_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hN))
  rw [chain_run st _ _ .dotted_as_name pos.val [] dasAlt
    (dotted_as_name_not_leftRec st) (dotted_as_name_body st) n]
  rfl

theorem parse_dotted_as_name_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .dotted_name import.parse_dotted_name c) :
    RuleSpec st toks src .dotted_as_name import.parse_dotted_as_name b := by
  rw [parse_dotted_as_name_eq]
  exact desc_rule_step st toks src .dotted_as_name dottedAsBody b
    (fun c hc => dotted_as_name_raw_step st toks src hr c (hN c hc))

end seedbed_python.parser
