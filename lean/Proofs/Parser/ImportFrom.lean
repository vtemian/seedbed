import Proofs.Parser.ImportFromMod
import Proofs.Parser.ImportFromDots
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem import_from_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .dotted_name import.parse_dotted_name x)
    (hL : ListSpec st toks src .import_from_targets import.parse_import_from_targets x)
    (hT : TargetsSolid toks src st x) :
    RawSpec st toks src .import_from (orElse fromModFn fromDotsFn) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  refine raw_of_alt st toks src seeds .import_from _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x fromModFn fromDotsFn _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val fromModAlt)
      (from_mod_alt st toks src seeds pos x _ hf hfit he hp hr hN hL hT)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (from_dots_alt st toks src seeds pos x _ hf hfit he hp hr hL hT)))
  rw [chain_run st _ _ .import_from pos.val [fromModAlt] fromDotsAlt
    (import_from_not_leftRec st) (import_from_body st) n]
  rfl

theorem parse_import_from_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .dotted_name import.parse_dotted_name c)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .import_from_targets import.parse_import_from_targets c)
    (hT : ∀ c, c.val + 1 = b.val → TargetsSolid toks src st c) :
    RuleSpec st toks src .import_from import.parse_import_from b := by
  rw [parse_import_from_eq]
  exact desc_rule_step st toks src .import_from (orElse fromModFn fromDotsFn) b
    (fun c hc => import_from_raw_step st toks src hr c (hN c hc) (hL c hc) (hT c hc))

def importStmtBody : RuleFn := orElse import.parse_import_name import.parse_import_from

theorem parse_import_stmt_eq : statement.parse_import_stmt = viaDescend importStmtBody := by
  funext src s pos x
  unfold statement.parse_import_stmt viaDescend importStmtBody orElse
  rfl

theorem import_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .import_stmt =
    .choice ([passAlt .import_name] ++ [passAlt .import_from]) := rfl

theorem import_stmt_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .import_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem import_stmt_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q i : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .import_stmt p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.importStmtAction, Spec.passOn]

theorem import_stmt_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hY : RuleSpec st toks src .import_name import.parse_import_name x)
    (hS : RuleSpec st toks src .import_from import.parse_import_from x) :
    RawSpec st toks src .import_stmt importStmtBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold importStmtBody
  refine raw_of_alt st toks src seeds .import_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x import.parse_import_name _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .import_name))
      (pass_alt st toks src seeds .import_stmt .import_name 0 _ pos x _
        (fun q v => import_stmt_actions st _ pos.val q 0 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hY)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .import_stmt .import_from 1 _ pos x _
        (fun q v => import_stmt_actions st _ pos.val q 1 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS)))
  rw [chain_run st _ _ .import_stmt pos.val [passAlt .import_name] (passAlt .import_from)
    (import_stmt_not_leftRec st) (import_stmt_body st) n]
  rfl

theorem parse_import_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hY : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .import_name import.parse_import_name c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .import_from import.parse_import_from c) :
    RuleSpec st toks src .import_stmt statement.parse_import_stmt b := by
  rw [parse_import_stmt_eq]
  exact desc_rule_step st toks src .import_stmt importStmtBody b
    (fun c hc => import_stmt_raw_step st toks src c (hY c hc) (hS c hc))

end seedbed_python.parser
