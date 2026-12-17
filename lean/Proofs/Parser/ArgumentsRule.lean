import Proofs.Parser.ArgsRule
import Proofs.Parser.ExprStart
import Proofs.Parser.PrimaryCallDef
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev argumentsAlt : Spec.Peg Spec.Rule := .seq [.ref .args, .opt (.tok .Comma), .ahead (.tok .Rpar)]

def argK (toks : List Spec.Tok) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q =>
    if Spec.kindAt toks q = some .Comma then
      if Spec.kindAt toks (q + 1) = some .Rpar then some (.ok (.seq [t, .opt (some (.tok q)), .empty]) (q + 1))
      else some .fail
    else
      if Spec.kindAt toks q = some .Rpar then some (.ok (.seq [t, .opt none, .empty]) q) else some .fail
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem cx_arguments (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    cx src toks p n argumentsAlt =
      (Spec.run Spec.pythonGrammar src toks n [] p .args).bind (argK toks) := by
  simp only [cx, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.Peg.isCut, Bool.or_false]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext res
  cases res with
  | ok t q =>
    by_cases h1 : Spec.kindAt toks q = some .Comma
    · by_cases h2 : Spec.kindAt toks (q + 1) = some .Rpar
      · simp [argK, h1, h2, Spec.optRes, Spec.aheadRes]
      · simp [argK, h1, h2, Spec.optRes, Spec.aheadRes]
    · by_cases h2 : Spec.kindAt toks q = some .Rpar
      · simp [argK, h2, Spec.optRes, Spec.aheadRes]
      · simp [argK, h1, h2, Spec.optRes, Spec.aheadRes]
  | fail => simp [argK]
  | cutFail => simp [argK]
  | error => simp [argK]


def argumentsBody : PairFnT ArgsT := fun src state pos val => do
  let (r1, state1) ← argument.parse_args src state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match ((alloc.vec.Vec tree.NodeId) × (alloc.vec.Vec tree.NodeId))
      ok (r2, state1)
    | some hit =>
      let «end» ← parser.optional state1 hit.«end» token.TokenKind.Comma
      let b ← parser.«at» state1 «end» token.TokenKind.Rpar
      if b
      then
        let r2 ← parser.matched hit.value «end»
        ok (r2, state1)
      else
        let r2 ← parser.no_match ((alloc.vec.Vec tree.NodeId) × (alloc.vec.Vec tree.NodeId))
        ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit ArgsT)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_arguments_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    expression.parse_arguments src s pos x =
      (if x > 32#usize then do
        let close ← parser.«at» s pos .Rpar
        if close then
          let r ← parser.no_match ArgsT
          ok (r, s)
        else viaDescendG argumentsBody src s pos x
      else viaDescendG argumentsBody src s pos x) := by
  unfold expression.parse_arguments viaDescendG argumentsBody
  rfl

theorem arguments_action (toks : List Spec.Tok) (p q : Nat) (v : Spec.Value)
    (o : Option (Spec.PTree Spec.Value)) :
    Spec.pythonGrammar.action src toks .arguments p q (.alt 0 (.seq [.val v, .opt o, .empty])) = v := by
  simp [grammar_action, Spec.spineAction, Spec.argumentsAction]

theorem arguments_body : Spec.pythonGrammar.body .arguments =
    .choice ([] ++ [argumentsAlt]) := rfl

theorem arguments_not_leftRec : Spec.pythonGrammar.leftRec .arguments = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem arguments_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .args seeds pos.val)
    (hK : SpecG toks src .args argument.parse_args y) :
    AltSpecG toks src seeds pos argumentsBody y
      (fun n => cx (specSrc src) (specToks toks) pos.val n argumentsAlt) f
      (fun nodes t hit => ActQG (specSrc src) (specToks toks) .arguments pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx (specSrc src) (specToks toks) pos.val n argumentsAlt) = fun n =>
      (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] pos.val .args).bind
        (argK (specToks toks)) := funext (fun n => cx_arguments _ _ pos.val n)
  rw [hF]
  unfold argumentsBody
  step with hK seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agreeG_of_agreesG (agreesG_fuel_le _ _ .args _ _ hf _ g6)
    (Q := fun t hit => ∃ v, t = .val v ∧ Hitty.mean hit.value v (viewOf s1)) (fun v _ h => ⟨v, rfl, h⟩)
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax _ => exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] pos.val .args).bind _) = none
        rw [show Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] pos.val .args = none from hAA]
        rfl
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit ArgsT))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
    | some hit =>
      rcases hit with ⟨⟨starred, keywords⟩, hend⟩
      simp only []
      obtain ⟨t, hev, v, rfl, hmv⟩ := hAA
      obtain ⟨gb1, gb2, gb3⟩ := g3
      step with optional_comma s1 hend as ⟨e2, he2⟩
      obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s1 he g1.1 hend e2 g4 gb2 he2
      step with at_kind_spec s1 e2 .Rpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 e2.val .Rpar g1.1 hlt hkk
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        refine ⟨g1, g2, ⟨by scalar_tac, o2, ⟨gb3.1, ?_⟩⟩, o1, ⟨g5, g7⟩, ?_⟩
        · have := gb3.2
          simp only [] at this ⊢
          scalar_tac
        · rcases o4 with ⟨hc, he3⟩ | ⟨hc, he3⟩
          · refine ⟨.seq [.val v, .opt (some (.tok hend.val)), .empty], ?_, v, arguments_action _ _ _ _ _, hmv⟩
            have hk2 : Spec.kindAt (specToks toks) (hend.val + 1) = some .Rpar := by rw [← he3]; exact hk'
            exact eventually_bind hev (eventually_const (fun n => by
              simp [argK, hc, hk2, he3]))
          · have he4 : e2 = hend := he3
            subst he4
            refine ⟨.seq [.val v, .opt none, .empty], ?_, v, arguments_action _ _ _ _ _, hmv⟩
            exact eventually_bind hev (eventually_const (fun n => by
              simp [argK, hk']))
      · rename_i hb
        have hk' : Spec.kindAt (specToks toks) e2.val ≠ some .Rpar :=
          kindAt_of_not_at toks s1 e2.val .Rpar g1.1 (fun h => hb (hbb.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit ArgsT))›
        refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => ?_))⟩
        rcases o4 with ⟨hc, he3⟩ | ⟨hc, he3⟩
        · have hk2 : Spec.kindAt (specToks toks) (hend.val + 1) ≠ some .Rpar := by rw [← he3]; exact hk'
          simp [argK, hc, hk2]
        · have he4 : e2 = hend := he3
          subst he4
          simp [argK, hc, hk']


theorem arguments_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hK : SpecG toks src .args argument.parse_args x) :
    RawSpecG toks src .arguments argumentsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG toks src seeds .arguments _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specG toks src seeds pos x _ _ _ 0 _
      (arguments_alt toks src seeds pos x _ (by scalar_tac) he hp
        (SeedsFit.lower hfit (by decide)) hK))
  rw [chain_run _ _ .arguments pos.val [] argumentsAlt (arguments_not_leftRec) (arguments_body) n]
  rfl

private theorem empty_arguments_fail (src : List Nat) (toks : List Spec.Tok) (p : Nat)
    (hk : Spec.kindAt toks p = some .Rpar) :
    SpecAns src toks .arguments p .noMatch := by
  refine ⟨rank .expression + 5, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_right_comm]
  have he := ExprStart.run_fail src toks p ⟨.Rpar, hk, rfl⟩
    (rank .expression + n + 3) [] (by intro a ha; contradiction) .expression rfl (by scalar_tac)
  rw [Spec.run_succ] at he
  simp only [grammar_leftRec, Spec.Rule.leftRecursive, grammar_body, Spec.Rule.body,
    Bool.false_eq_true, ↓reduceIte, Spec.keep_nil] at he
  simp [Spec.parseRule, Spec.run_succ, grammar_leftRec, Spec.Rule.leftRecursive, grammar_body,
    Spec.Rule.body, Spec.Body.arguments, Spec.Body.args, Spec.Body.kwargs,
    Spec.Body.kwarg_or_starred, Spec.Body.kwarg_or_double_starred, Spec.Body.starred_expression,
    Spec.Body.assignment_expression, Spec.Body.rule, Spec.exec, Spec.execSeq, Spec.execChoice,
    Spec.ruleRes, Spec.seedFor, hk, he, Spec.Res.outcome]

theorem parse_arguments_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hK : ∀ c, c.val + 1 = b.val → SpecG toks src .args argument.parse_args c) :
    SpecG toks src .arguments expression.parse_arguments b := by
  intro seeds s pos he hfit hg hp hml hm hms
  have full := desc_g_step toks src .arguments argumentsBody b
    (fun c hc => arguments_raw_step toks src c (hK c hc)) seeds s pos he hfit hg hp hml hm hms
  rw [parse_arguments_eq]
  split
  · step with at_kind_spec s pos .Rpar
      (fun k => by cases k <;> simp [token.TokenKind.read_discriminant]) as ⟨close, hc⟩
    split
    · obtain ⟨hl, hk⟩ := hc.mp (by assumption)
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit ArgsT))›
      exact ⟨hg, Grow.refl _, trivial, trivial, hm,
        empty_arguments_fail _ _ _ (kindAt_of_at _ s _ _ hg.1 hl hk), hms⟩
    · exact full
  · exact full

theorem argsSpec_of_specG (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (R : Spec.Rule) (f : ArgsFn) (b : Usize) (h : SpecG (T := ArgsT) toks src R f b) : ArgsSpec toks src R f b := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine WP.spec_mono (h seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨a1, a2, ?_, ?_, a5, ?_, a7⟩
  · match r, a3 with
    | .Ok none, _ => trivial
    | .Ok (some hit), ⟨h1, h2, ⟨h3, h4⟩, _⟩ => exact ⟨h1, h2, h3, h4⟩
    | .Err _, _ => trivial
  · match r, a4 with
    | .Ok none, _ => trivial
    | .Ok (some hit), h => exact h
    | .Err _, _ => trivial
  · match r, a6 with
    | .Ok none, h => exact h
    | .Ok (some hit), ⟨v, h1, xs, ks, hv, h2, h3⟩ =>
      rw [hv] at h1
      exact ⟨xs, ks, h1, h2, h3⟩
    | .Err (.InvalidSyntax _), h => exact h
    | .Err (.TooDeep _), h => exact h
    | .Err .TooLarge, h => exact h

end seedbed_python.parser
