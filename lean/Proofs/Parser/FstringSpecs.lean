import Proofs.Parser.StringRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kind_fmiddle (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.FstringMiddle.read_discriminant ↔ k = .FstringMiddle := by
  cases k <;> simp [token.TokenKind.read_discriminant]

def fieldFn : RuleFn := fun src s pos x => string.parse_fstring_replacement_field src s pos x

def formatSpecBody : RuleFn := tokElse .FstringMiddle (constProd .Str) fieldFn

theorem parse_fstring_format_spec_eq : string.parse_fstring_format_spec = viaDescend formatSpecBody := by
  funext src s pos x
  unfold string.parse_fstring_format_spec viaDescend formatSpecBody tokElse fieldFn constProd
  rfl

theorem format_spec_body : Spec.pythonGrammar.body .fstring_format_spec =
    .choice ([.seq [.tok .FstringMiddle]] ++ [passAlt .fstring_replacement_field]) := rfl

theorem format_spec_not_leftRec :
    Spec.pythonGrammar.leftRec .fstring_format_spec = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem format_spec_actions (toks : List Spec.Tok) (p q : Nat) :
    (∀ a, Spec.pythonGrammar.action src toks .fstring_format_spec p q (.alt 0 (.seq [.tok a])) =
      .node (.constant .Str (Spec.tokSpan toks a))) ∧
    (∀ v, Spec.pythonGrammar.action src toks .fstring_format_spec p q (.alt 1 (.seq [.val (.node v)])) =
      .node v) := by
  refine ⟨fun a => ?_, fun v => ?_⟩
  all_goals simp [grammar_action, Spec.spineAction,
    Spec.fstringFormatSpecAction]

theorem format_spec_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hF : RuleSpec toks src .fstring_replacement_field string.parse_fstring_replacement_field x) :
    RawSpec toks src .fstring_format_spec formatSpecBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold formatSpecBody
  refine raw_of_alt toks src seeds .fstring_format_spec _ x pos s _ (fun n => ?_) hg hml hm hms
    (tok_else_spec toks src seeds pos x .FstringMiddle kind_fmiddle (by simp [Spec.isLayoutKind])
      (constProd .Str) (fun sp => .constant .Str sp) fieldFn _ ((x.val + 1) / 2 - 1) 0
      (ActQ (specSrc src) (specToks toks) .fstring_format_spec pos.val) hr hp
      (fun nodes hit he' hk hm' => ⟨_, by
        rw [he', (format_spec_actions _ pos.val _).1, tokSpan_spec toks pos.val hp], hm'⟩)
      (const_prod toks .Str .Str rfl)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds .fstring_format_spec
        .fstring_replacement_field 1 _ pos x _ (fun q v => (format_spec_actions _ pos.val q).2 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hF)))
  rw [chain_run _ _ .fstring_format_spec pos.val [.seq [.tok .FstringMiddle]]
    (passAlt .fstring_replacement_field) (format_spec_not_leftRec) (format_spec_body) n]
  rfl

theorem parse_fstring_format_spec_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .fstring_replacement_field string.parse_fstring_replacement_field c) :
    RuleSpec toks src .fstring_format_spec string.parse_fstring_format_spec b := by
  rw [parse_fstring_format_spec_eq]
  exact desc_rule_step toks src .fstring_format_spec formatSpecBody b
    (fun c hc => format_spec_raw_step toks src hr c (hF c hc))

def middleBody : RuleFn := orElse fieldFn (tokElse .FstringMiddle (constProd .Str) noMatchFn)

theorem parse_fstring_middle_eq : string.parse_fstring_middle = viaDescend middleBody := by
  funext src s pos x
  unfold string.parse_fstring_middle viaDescend middleBody orElse tokElse fieldFn constProd noMatchFn
  rfl

theorem middle_body : Spec.pythonGrammar.body .fstring_middle =
    .choice ([passAlt .fstring_replacement_field] ++ [.seq [.tok .FstringMiddle]]) := rfl

theorem middle_not_leftRec :
    Spec.pythonGrammar.leftRec .fstring_middle = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem middle_actions (toks : List Spec.Tok) (p q : Nat) :
    (∀ v, Spec.pythonGrammar.action src toks .fstring_middle p q (.alt 0 (.seq [.val (.node v)])) =
      .node v) ∧
    (∀ a, Spec.pythonGrammar.action src toks .fstring_middle p q (.alt 1 (.seq [.tok a])) =
      .node (.constant .Str (Spec.tokSpan toks a))) := by
  refine ⟨fun v => ?_, fun a => ?_⟩
  all_goals simp [grammar_action, Spec.spineAction,
    Spec.fstringMiddleAction]

theorem middle_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hF : RuleSpec toks src .fstring_replacement_field string.parse_fstring_replacement_field x) :
    RawSpec toks src .fstring_middle middleBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold middleBody
  refine raw_of_alt toks src seeds .fstring_middle _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x fieldFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (passAlt .fstring_replacement_field))
      (pass_alt toks src seeds .fstring_middle .fstring_replacement_field 0 _ pos x _
        (fun q v => (middle_actions _ pos.val q).1 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hF)
      (tok_else_spec toks src seeds pos x .FstringMiddle kind_fmiddle (by simp [Spec.isLayoutKind])
        (constProd .Str) (fun sp => .constant .Str sp) noMatchFn (fun _ => some .fail)
        ((x.val + 1) / 2 - 1) 1 _ hr hp
        (fun nodes hit he' hk hm' => ⟨_, by
          rw [he', (middle_actions _ pos.val _).2, tokSpan_spec toks pos.val hp], hm'⟩)
        (const_prod toks .Str .Str rfl) (noMatch_alt toks src seeds pos x _ _)))
  rw [chain_run _ _ .fstring_middle pos.val [passAlt .fstring_replacement_field]
    (.seq [.tok .FstringMiddle]) (middle_not_leftRec) (middle_body) n]
  rfl

theorem parse_fstring_middle_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .fstring_replacement_field string.parse_fstring_replacement_field c) :
    RuleSpec toks src .fstring_middle string.parse_fstring_middle b := by
  rw [parse_fstring_middle_eq]
  exact desc_rule_step toks src .fstring_middle middleBody b
    (fun c hc => middle_raw_step toks src hr c (hF c hc))

end seedbed_python.parser
