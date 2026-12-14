import Proofs.Parser.ForStmtRule
import Proofs.Parser.WithItem
import Proofs.Parser.Gather3
import Proofs.Parser.ImportFromAsNames
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev withG : Spec.Peg Spec.Rule := .gather (.tok .Comma) (.ref .with_item)

def ItemsHit (toks : alloc.vec.Vec token.Token) (q : Usize) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => q.val < hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧ SolidEnd toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

theorem gstep_mono (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (e : Nat) :
    Mono (fun n => GStep st src toks k N n e) := by
  intro n m h
  unfold GStep
  apply Spec.afterSep_le
  · exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ e
  · intro q
    exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ q

def ItemsAgree (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (q f : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => ∀ rest acc, Eventually (fun n => SQ st src toks n (withG :: rest) acc q) .fail
  | .Ok (some hit) => ∃ L : List (Spec.PTree Spec.Value), MeansAll nodes hit.value.val (Spec.nodesOf L) ∧
      (∀ rest acc (x : Spec.Res Spec.Value),
        Eventually (fun n => SQ st src toks n rest (acc ++ [.list L]) hit.«end».val) x →
        Eventually (fun n => SQ st src toks n (withG :: rest) acc q) x) ∧
      (∀ rest acc, SQ st src toks f rest (acc ++ [.list L]) hit.«end».val = none →
        SQ st src toks f (withG :: rest) acc q = none)
  | .Err (.InvalidSyntax _) => ∀ rest acc, Eventually (fun n => SQ st src toks n (withG :: rest) acc q) .error
  | .Err (.TooDeep _) => ∀ rest acc, SQ st src toks f (withG :: rest) acc q = none
  | .Err .TooLarge => nodes.Big

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (q : Nat)

theorem wg_eq (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc q) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q .with_item).bind
        (gatherK st src toks .Comma .with_item n rest acc) :=
  funext (fun n => sq_gather st src toks .Comma .with_item n rest acc q)

theorem wg_fail (h : SpecAns st (specSrc src) (specToks toks) .with_item q .noMatch)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc q) .fail := by
  rw [wg_eq]
  exact eventually_bind (ev_run h) (eventually_const (fun n => rfl))

theorem wg_error (h : SpecAns st (specSrc src) (specToks toks) .with_item q .error)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc q) .error := by
  rw [wg_eq]
  exact eventually_bind (ev_run h) (eventually_const (fun n => rfl))

theorem wg_none (f : Nat) (h : Spec.parseRule (Spec.grammar st) (specSrc src) (specToks toks) f .with_item q = none)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    SQ st (specSrc src) (specToks toks) f (withG :: rest) acc q = none := by
  rw [sq_gather, run_none_of_parseRule h]
  rfl

theorem wg_then_none (p q f : Nat) (t : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value))
    (e' : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p .with_item) (.ok t q))
    (h : IterAns (GStep st src toks .Comma .with_item) toks.val.length [t] q (.ok (.list L) e'))
    (hn : SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e' = none) :
    SQ st (specSrc src) (specToks toks) f (withG :: rest) acc p = none := by
  rw [sq_gather]
  cases hr : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] p .with_item with
  | none => rfl
  | some a =>
    have hu := eventually_unique (mono_run st (specSrc src) (specToks toks) p .with_item) hev f hr
    subst hu
    simp only [Option.bind_some, gatherK]
    cases hi : Spec.iterate (GStep st src toks .Comma .with_item f) (toks.val.length + 1) q [t] with
    | none => rfl
    | some a' =>
      obtain ⟨n₀, hn0⟩ := h
      have hfin : Eventually (fun n => Spec.iterate (GStep st src toks .Comma .with_item n) (toks.val.length + 1) q [t])
          (.ok (.list L) e') :=
        ⟨n₀, fun n hn' => hn0 n (toks.val.length + 1) hn' (Nat.lt_succ_of_le (Nat.sub_le _ _))⟩
      have hmono : Mono (fun n => Spec.iterate (GStep st src toks .Comma .with_item n) (toks.val.length + 1) q [t]) :=
        fun n m h => Spec.iterate_le (fun e => gstep_mono st src toks .Comma .with_item e n m h) _ _ (Nat.le_refl _) q [t]
      have hu2 := eventually_unique hmono hfin f hi
      subst hu2
      simpa only [Option.bind_some, kont] using hn

end

theorem with_items_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (q : Usize)
    (hfit : SeedsFit .with_item seeds q.val) (hp : q.val < toks.val.length)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.with_items src s q y ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ItemsHit toks q r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      ItemsAgree st (specSrc src) (specToks toks) q.val f (viewOf s') r ⦄ := by
  unfold compound.with_items
  step with hW seeds s q he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have ht1 := g1.1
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
      refine ⟨g1, g2, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact wg_error st src _ q.val g6
      | TooDeep o => exact wg_none st src _ q.val f (parseRule_none_le st _ _ hf g6)
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, ⟨g5, g7⟩, wg_fail st src _ q.val g6⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hadv : q.val < first.«end».val := by
        have hpl : q.val ≤ (specToks toks).length := by
          simp only [specToks, List.length_map]
          exact Nat.le_of_lt hp
        exact specAns_adv st _ _ .with_item q.val _ _ (by decide) hpl hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with gather_step st toks src seeds hr .CommaWithItem (tokThen .Comma compound.parse_with_item)
        .Comma .with_item y f first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt st toks src seeds .Comma .with_item compound.parse_with_item e y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hW) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
        g32 g4 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact fun rest acc => gatherR_error st src _ .Comma .with_item _ _ _ rest acc hev b3
          | TooDeep o =>
            exact fun rest acc => gatherR_none st src _ .Comma .with_item _ _ f _ rest acc hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have hlen := iterAns_len _ _ _ _ _ _ c8
        have hcl := collects_length c7
        simp only [List.length_cons, List.length_map] at hlen
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        refine ⟨b1, g2.trans b2, ⟨by scalar_tac, c1.1, c3⟩, ⟨c4, c5⟩,
          .val (.node av) :: acc'.map gUnwrap, ?_, ?_⟩
        · simp only [c6, collects_nodesOf c7, Spec.nodesOf]
          exact meansAll_cons (hmv.grow b2.2) c7
        · exact ⟨fun rest acc x hrest => gatherR_ok st src _ .Comma .with_item _ _ _ _ _ rest acc hev c8 hrest,
            fun rest acc hn => wg_then_none st src _ _ _ f _ _ _ rest acc hev c8 hn⟩

end seedbed_python.parser
