import Proofs.Parser.ImportFromAsNames
import Proofs.Parser.ListCallee
import Proofs.Parser.Lookahead
import Proofs.Parser.Optional
import Proofs.Parser.FstringFieldAlt
import Proofs.Parser.ListStatement
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def targetsParenAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Lpar, .ref .import_from_as_names, .opt (.tok .Comma), .tok .Rpar]

def targetsPlainAlt : Spec.Peg Spec.Rule := .seq [.ref .import_from_as_names, .notAhead (.tok .Comma)]

def targetsStarAlt : Spec.Peg Spec.Rule := .seq [.tok .Star]

def targetsParenFn : ListFn := fun src s pos x => import.targets_parenthesised src s pos x

def targetsPlainFn : ListFn := fun src s pos x => import.targets_plain src s pos x

def targetsStarFn : ListFn := fun _ s pos _ => import.targets_star s pos

theorem parse_import_from_targets_eq : import.parse_import_from_targets =
    viaDescendL (orElseV targetsParenFn (orElseV targetsPlainFn targetsStarFn)) := by
  funext src s pos x
  unfold import.parse_import_from_targets viaDescendL orElseV targetsParenFn targetsPlainFn targetsStarFn
  rfl

theorem import_from_targets_body (st : Spec.Stubs) : (Spec.grammar st).body .import_from_targets =
    .choice ([targetsParenAlt, targetsPlainAlt] ++ [targetsStarAlt]) := rfl

theorem import_from_targets_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .import_from_targets = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem targets_act0 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q a b : Nat)
    (ns : List Spec.Node) (o : Option (Spec.PTree Spec.Value)) :
    (Spec.grammar st).action src toks .import_from_targets p q
      (.alt 0 (.seq [.tok a, .val (.nodes ns), .opt o, .tok b])) = .nodes ns := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.importFromTargetsAction]

theorem targets_act1 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .import_from_targets p q
      (.alt 1 (.seq [.val (.nodes ns), .empty])) = .nodes ns := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.importFromTargetsAction]

theorem targets_act2 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q i : Nat) :
    (Spec.grammar st).action src toks .import_from_targets p q (.alt 2 (.seq [.tok i])) =
      .nodes [.importAlias (Spec.tokSpan toks i) none (Spec.extra toks p q)] := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.importFromTargetsAction]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem sq_paren_ok (acc : List (Spec.PTree Spec.Value)) (q after : Nat)
    (hopt : (Spec.kindAt toks q = some .Comma ∧ after = q + 1) ∨
      (Spec.kindAt toks q ≠ some .Comma ∧ after = q))
    (hr : Spec.kindAt toks after = some .Rpar) :
    ∃ X, ∀ n, SQ st src toks n [.opt (.tok .Comma), .tok .Rpar] acc q =
      some (.ok (.seq (acc ++ [.opt X, .tok after])) (after + 1)) := by
  rcases hopt with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact ⟨some (.tok q), fun n => by simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h1, hr]⟩
  · exact ⟨none, fun n => by simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, hr]⟩

theorem sq_paren_fail (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q after : Nat)
    (hopt : (Spec.kindAt toks q = some .Comma ∧ after = q + 1) ∨
      (Spec.kindAt toks q ≠ some .Comma ∧ after = q))
    (hr : Spec.kindAt toks after ≠ some .Rpar) :
    SQ st src toks n [.opt (.tok .Comma), .tok .Rpar] acc q = some .fail := by
  rcases hopt with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h1, hr]
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h1, hr]

end

theorem lcv_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop}
    (e : error.ParseError)
    (a : AgreesL st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    AgreeV (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

theorem lcv_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (a : SpecAns st (specSrc src) (specToks toks) N q .noMatch) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .fail :=
  lc_none st toks src N q rest acc a

theorem lcv_yes (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q after : Nat) (vs : List Spec.Node) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (T : Spec.Res Spec.Value)
    (a : SpecAns st (specSrc src) (specToks toks) N q (.matched (.nodes vs) after))
    (hT : ∀ n, SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val (.nodes vs)]) after = some T) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) T :=
  lc_yes st toks src N q after vs rest acc T a hT

theorem targets_paren_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .import_from_targets seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hL : ListSpec st toks src .import_from_as_names import.parse_import_from_as_names x) :
    AltSpecV st toks src seeds pos targetsParenFn x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n targetsParenAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold targetsParenFn import.targets_parenthesised
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n targetsParenAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .import_from_as_names).bind
          (kont st (specSrc src) (specToks toks) n [.opt (.tok .Comma), .tok .Rpar] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hi' : i.val = pos.val + 1 := hi
    rw [hi'] at g6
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
        exact ⟨g1, g2, trivial, trivial, trivial, lcv_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lcv_none st toks src _ _ _ _ g6⟩
      | some names =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with optional_exact s1 names.«end» .Comma
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨after, hopt⟩
        have hopt' : (Spec.kindAt (specToks toks) names.«end».val = some .Comma ∧
              after.val = names.«end».val + 1) ∨
            (Spec.kindAt (specToks toks) names.«end».val ≠ some .Comma ∧ after.val = names.«end».val) := by
          rcases hopt with ⟨⟨hl, hk⟩, hq⟩ | ⟨hn, hq⟩
          · exact Or.inl ⟨kindAt_of_at toks s1 _ .Comma g1.1 hl hk, hq⟩
          · exact Or.inr ⟨kindAt_of_not_at toks s1 _ _ g1.1 hn, hq⟩
        step with at_kind_spec s1 after .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 after.val .Rpar g1.1 hlt1 hk1
          have hlt1' : after.val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[after.val]).kind = .Rpar := by
            have := g1.1
            subst this
            exact hk1
          step as ⟨i1, hi1⟩
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some _)›
          obtain ⟨X, hX⟩ := sq_paren_ok st (specSrc src) (specToks toks) ([.tok pos.val] ++ [.val (.nodes vs)])
            names.«end».val after.val hopt' hk1'
          refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac, ?_, h34⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
            ⟨g5, g7⟩, .seq [.tok pos.val, .val (.nodes vs), .opt X, .tok after.val],
            lcv_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by rw [hX n]; simp [hi1]),
            vs, targets_act0 st _ _ _ _ _ _ _ _, hmv⟩
          · rcases h33 with h | h
            · exact Or.inl (by scalar_tac)
            · exact Or.inr h
          · have e : i1.val - 1 = after.val := by scalar_tac
            simp only [e, hkt]
            decide
        · rename_i hbb1
          have hk1n : Spec.kindAt (specToks toks) after.val ≠ some .Rpar :=
            kindAt_of_not_at toks s1 after.val .Rpar g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lcv_yes st toks src _ _ _ vs _ _ _ hsa
            (fun n => sq_paren_fail st _ _ n _ _ _ hopt' hk1n)⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, targetsParenAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem targets_plain_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .import_from_targets seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hL : ListSpec st toks src .import_from_as_names import.parse_import_from_as_names x) :
    AltSpecV st toks src seeds pos targetsPlainFn x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n targetsPlainAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n targetsPlainAlt) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
        .import_from_as_names).bind (nfK (specToks toks) .Comma) :=
    funext (fun n => nf_eq st _ _ pos.val n .import_from_as_names .Comma)
  rw [hF]
  unfold targetsPlainFn import.targets_plain
  step with hL seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agreeV_of_agreesL (agreesL_fuel_le st _ _ .import_from_as_names _ _ hf _ g6)
    (Q := fun _ _ => True) (fun _ _ _ => trivial)
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax _ => exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val
          .import_from_as_names).bind _) = none
        rw [show Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val
          .import_from_as_names = none from hAA]
        rfl
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
    | some hit =>
      simp only []
      obtain ⟨vs, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      step with at_kind_spec s1 hit.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val .Comma g1.1 hlt hkk
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, nfK, hk']))⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val .Comma g1.1 (fun h => hb (hbb.mpr h))
        simp only [WP.spec_ok]
        refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, .seq [.val (.nodes vs), .empty], ?_,
          ⟨vs, targets_act1 st _ _ _ _ _, hmv⟩⟩
        exact eventually_bind hev (eventually_const (fun n => by simp [resOf, nfK, hk']))

theorem targets_star_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hr : Room toks) :
    AltSpecV st toks src seeds pos targetsStarFn x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n targetsStarAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes (.alt 2 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold targetsStarFn import.targets_star
  step with at_kind_spec s pos .Star (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Star ht hlt hkk
    have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i, hi⟩
    step with node_range_exact s pos i hlt hi as ⟨tr, htr⟩
    step with add_node_next toks s (.Alias ⟨tr, none⟩) pos i hg hr hlt hi as ⟨r, s1, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hv⟩
    · step as ⟨cf, hcf⟩
      simp only [unbranch] at hcf
      cases cf with
      | Continue v => cases hcf
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [core.result.Result.Err.injEq] at hcf
          subst hcf
          step*
          subst_vars
          exact ⟨f1, f2, trivial, trivial, trivial, hbig⟩
    · step as ⟨cf, hcf⟩
      simp only [unbranch] at hcf
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e => cases hcf
      | Continue val =>
        simp only [core.result.Result.Ok.injEq] at hcf
        subst hcf
        step with singleton_seq_content id as ⟨v, hv'⟩
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        have e1 : i.val - 1 = pos.val := by scalar_tac
        have hkt : (toks.val[pos.val]'hlt').kind = .Star := by
          simp only [← ht]; exact hkk
        have hs2 : Spec.isLayoutKind (toks.val[i.val - 1]'(by rw [e1]; exact hlt')).kind = false := by
          simp only [e1, hkt]
          rfl
        have hrng : (s.tokens.val[pos.val]).range = (toks.val[pos.val]'hlt').range := by simp only [ht]
        subst htr
        refine ⟨f1, f2, ⟨by scalar_tac, by scalar_tac, Or.inr (by simp [hv']), ?_⟩,
          ⟨by scalar_tac, by scalar_tac, ?_⟩,
          ⟨by rw [f3]; exact MemoCorrect.grow hm f2.2, by rw [f3]; exact hms⟩,
          .seq [.tok pos.val], eventually_const (fun n => by
            show SQ st _ _ n [.tok .Star] [] pos.val = _
            simp only [SQ_tok, hk', ↓reduceIte, SQ_nil, List.nil_append, hi]),
          [.importAlias (Spec.tokSpan (specToks toks) pos.val) none (Spec.extra (specToks toks) pos.val i.val)],
          targets_act2 st _ _ _ _ _, ?_⟩
        · intro id' hid'
          simp only [hv', List.mem_singleton] at hid'
          subst hid'
          rw [viewOf_nodes hv]
          simp [hid]
        · simp only [e1, hkt]
          decide
        · rw [hv', tokspan_eq toks pos.val hlt', extra_range toks pos.val i.val hlt' (by rw [e1]; exact hlt')
            (by scalar_tac) hs2]
          simp only [e1, ← hrng]
          exact MeansAll.single (by
            have := alias_means (viewOf s) id ⟨(s.tokens.val[pos.val]).range.start,
              (s.tokens.val[pos.val]).range.«end»⟩ none (s.tokens.val[pos.val]).range hid
            simpa [hv, Option.map] using this)
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Star ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, targetsStarAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem import_from_targets_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hL : ListSpec st toks src .import_from_as_names import.parse_import_from_as_names x) :
    RawSpecL st toks src .import_from_targets
      (orElseV targetsParenFn (orElseV targetsPlainFn targetsStarFn)) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have Q := fun (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit (alloc.vec.Vec tree.NodeId)) =>
    ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes t hit
  have A2 := last_specV st toks src seeds pos x targetsStarFn _ ((x.val + 1) / 2 - 1) 2
    (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes t hit)
    (targets_star_alt st toks src seeds pos x _ hr)
  have A1 := orElseV_spec st toks src seeds pos x targetsPlainFn targetsStarFn _ _ ((x.val + 1) / 2 - 1) 1
    (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes t hit)
    (cx_mono st _ _ pos.val _)
    (targets_plain_alt st toks src seeds pos x _ hf hfit he hp hL) A2
  have A0 := orElseV_spec st toks src seeds pos x targetsParenFn _ _ _ ((x.val + 1) / 2 - 1) 0
    (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .import_from_targets pos.val nodes t hit)
    (cx_mono st _ _ pos.val _)
    (targets_paren_alt st toks src seeds pos x _ hf hfit he hp hL) A1
  refine raw_of_altV st toks src seeds .import_from_targets _ x pos s _ (fun n => ?_) hg hml hm hms A0
  rw [chain_run st _ _ .import_from_targets pos.val [targetsParenAlt, targetsPlainAlt] targetsStarAlt
    (import_from_targets_not_leftRec st) (import_from_targets_body st) n]
  rfl

theorem parse_import_from_targets_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .import_from_as_names import.parse_import_from_as_names c) :
    ListSpec st toks src .import_from_targets import.parse_import_from_targets b := by
  rw [parse_import_from_targets_eq]
  exact desc_list_step st toks src .import_from_targets _ b
    (fun c hc => import_from_targets_raw_step st toks src hr c (hL c hc))

end seedbed_python.parser
