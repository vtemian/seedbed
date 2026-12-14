import Proofs.Parser.StringRule
import Proofs.Parser.TstringFmtField
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kind_tmiddle (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.TstringMiddle.read_discriminant ↔ k = .TstringMiddle := by
  cases k <;> simp [token.TokenKind.read_discriminant]

def tfieldFn : RuleFn := fun src s pos x => string.parse_tstring_format_spec_replacement_field src s pos x

def tFormatSpecBody : RuleFn := tokElse .TstringMiddle (constProd .Str) tfieldFn

theorem parse_tstring_format_spec_eq : string.parse_tstring_format_spec = viaDescend tFormatSpecBody := by
  funext src s pos x
  unfold string.parse_tstring_format_spec viaDescend tFormatSpecBody tokElse tfieldFn constProd
  rfl

theorem tformat_spec_body (st : Spec.Stubs) : (Spec.grammar st).body .tstring_format_spec =
    .choice ([.seq [.tok .TstringMiddle]] ++ [passAlt .tstring_format_spec_replacement_field]) := rfl

theorem tformat_spec_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .tstring_format_spec = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem tformat_spec_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ a, (Spec.grammar st).action src toks .tstring_format_spec p q (.alt 0 (.seq [.tok a])) =
      .node (.constant .Str (Spec.tokSpan toks a))) ∧
    (∀ v, (Spec.grammar st).action src toks .tstring_format_spec p q (.alt 1 (.seq [.val (.node v)])) =
      .node v) := by
  refine ⟨fun a => ?_, fun v => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.fstringFormatSpecAction]

theorem tformat_spec_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hF : RuleSpec st toks src .tstring_format_spec_replacement_field string.parse_tstring_format_spec_replacement_field x) :
    RawSpec st toks src .tstring_format_spec tFormatSpecBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold tFormatSpecBody
  refine raw_of_alt st toks src seeds .tstring_format_spec _ x pos s _ (fun n => ?_) hg hml hm hms
    (tok_else_spec st toks src seeds pos x .TstringMiddle kind_tmiddle (by simp [Spec.isLayoutKind])
      (constProd .Str) (fun sp => .constant .Str sp) tfieldFn _ ((x.val + 1) / 2 - 1) 0
      (ActQ st (specSrc src) (specToks toks) .tstring_format_spec pos.val) hr hp
      (fun nodes hit he' hk hm' => ⟨_, by
        rw [he', (tformat_spec_actions st _ pos.val _).1, tokSpan_spec toks pos.val hp], hm'⟩)
      (const_prod toks .Str .Str rfl)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds .tstring_format_spec
        .tstring_format_spec_replacement_field 1 _ pos x _ (fun q v => (tformat_spec_actions st _ pos.val q).2 v)
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hF)))
  rw [chain_run st _ _ .tstring_format_spec pos.val [.seq [.tok .TstringMiddle]]
    (passAlt .tstring_format_spec_replacement_field) (tformat_spec_not_leftRec st) (tformat_spec_body st) n]
  rfl

theorem parse_tstring_format_spec_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .tstring_format_spec_replacement_field string.parse_tstring_format_spec_replacement_field c) :
    RuleSpec st toks src .tstring_format_spec string.parse_tstring_format_spec b := by
  rw [parse_tstring_format_spec_eq]
  exact desc_rule_step st toks src .tstring_format_spec tFormatSpecBody b
    (fun c hc => tformat_spec_raw_step st toks src hr c (hF c hc))

def tmFieldFn : RuleFn := fun src s pos x => string.parse_tstring_replacement_field src s pos x

def tMiddleBody : RuleFn := orElse tmFieldFn (tokElse .TstringMiddle (constProd .Str) noMatchFn)

theorem parse_tstring_middle_eq : string.parse_tstring_middle = viaDescend tMiddleBody := by
  funext src s pos x
  unfold string.parse_tstring_middle viaDescend tMiddleBody orElse tokElse tmFieldFn constProd noMatchFn
  rfl

theorem tmiddle_body (st : Spec.Stubs) : (Spec.grammar st).body .tstring_middle =
    .choice ([passAlt .tstring_replacement_field] ++ [.seq [.tok .TstringMiddle]]) := rfl

theorem tmiddle_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .tstring_middle = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem tmiddle_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ v, (Spec.grammar st).action src toks .tstring_middle p q (.alt 0 (.seq [.val (.node v)])) =
      .node v) ∧
    (∀ a, (Spec.grammar st).action src toks .tstring_middle p q (.alt 1 (.seq [.tok a])) =
      .node (.constant .Str (Spec.tokSpan toks a))) := by
  refine ⟨fun v => ?_, fun a => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.fstringMiddleAction]

theorem tmiddle_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hF : RuleSpec st toks src .tstring_replacement_field string.parse_tstring_replacement_field x) :
    RawSpec st toks src .tstring_middle tMiddleBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold tMiddleBody
  refine raw_of_alt st toks src seeds .tstring_middle _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x tmFieldFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .tstring_replacement_field))
      (pass_alt st toks src seeds .tstring_middle .tstring_replacement_field 0 _ pos x _
        (fun q v => (tmiddle_actions st _ pos.val q).1 v)
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hF)
      (tok_else_spec st toks src seeds pos x .TstringMiddle kind_tmiddle (by simp [Spec.isLayoutKind])
        (constProd .Str) (fun sp => .constant .Str sp) noMatchFn (fun _ => some .fail)
        ((x.val + 1) / 2 - 1) 1 _ hr hp
        (fun nodes hit he' hk hm' => ⟨_, by
          rw [he', (tmiddle_actions st _ pos.val _).2, tokSpan_spec toks pos.val hp], hm'⟩)
        (const_prod toks .Str .Str rfl) (noMatch_alt st toks src seeds pos x _ _)))
  rw [chain_run st _ _ .tstring_middle pos.val [passAlt .tstring_replacement_field]
    (.seq [.tok .TstringMiddle]) (tmiddle_not_leftRec st) (tmiddle_body st) n]
  rfl

theorem parse_tstring_middle_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .tstring_replacement_field string.parse_tstring_replacement_field c) :
    RuleSpec st toks src .tstring_middle string.parse_tstring_middle b := by
  rw [parse_tstring_middle_eq]
  exact desc_rule_step st toks src .tstring_middle tMiddleBody b
    (fun c hc => tmiddle_raw_step st toks src hr c (hF c hc))

end seedbed_python.parser
