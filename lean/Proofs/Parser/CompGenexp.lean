import Proofs.Parser.CompBracket
import Proofs.Parser.KeywordArgument
import Proofs.Parser.NamedExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def genElem : Spec.Peg Spec.Rule :=
  .choice [.ref .assignment_expression, .seq [.ref .expression, .notAhead (.tok .ColonEqual)]]

def compAltS2 (kO kC : token.TokenKind) (I : Spec.Peg Spec.Rule) : Spec.Peg Spec.Rule :=
  .seq [.tok kO, I, .ref .for_if_clauses, .tok kC]

theorem agree_afterE (src : List Nat) (toks : List Spec.Tok) (I : Spec.Peg Spec.Rule)
    (C : Spec.Rule) (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => cx src toks p n I) (.ok t q))
    (h : Agree (fun n => (Spec.run Spec.pythonGrammar src toks n [] q C).bind
      (kont src toks n rest (acc ++ [t]))) f Q L r) :
    Agree (fun n => (cx src toks p n I).bind (kont src toks n (.ref C :: rest) acc)) f Q L r :=
  agree_bind (cx_mono src toks p I) hev (by simpa only [kont_ref] using h)

theorem ev_afterE (src : List Nat) (toks : List Spec.Tok) (I : Spec.Peg Spec.Rule)
    (C : Spec.Rule) (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => cx src toks p n I) (.ok t q))
    (h : Eventually (fun n => (Spec.run Spec.pythonGrammar src toks n [] q C).bind
      (kont src toks n rest (acc ++ [t]))) x) :
    Eventually (fun n => (cx src toks p n I).bind (kont src toks n (.ref C :: rest) acc)) x :=
  eventually_bind hev (by simpa only [kont_ref] using h)

theorem comp_alt2 (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (I : Spec.Peg Spec.Rule) (hI : I.isCut = false) (kO kC : token.TokenKind) (fE : RuleFn)
    (mk : tree.NodeId → tree.NodeList → tree.NodeKind) (kind : String)
    (QS : Spec.PTree Spec.Value → Spec.Node → Prop)
    (hkO : ∀ k', k'.read_discriminant = kO.read_discriminant ↔ k' = kO)
    (hkC : ∀ k', k'.read_discriminant = kC.read_discriminant ↔ k' = kC)
    (hOne : kO ≠ .EndOfFile) (hlay : Spec.isLayoutKind kC = false)
    (hmean : ∀ (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
      (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat),
      id.val = l.nodes.length → slice l.lists nl.start.val nl.len.val = some ids →
      meaning l k e = some a → ids.mapM (meaning l k) = some vs →
      Means (l.push ⟨mk e nl, range⟩) id (.ext kind (a :: vs) (specSpan range)))
    (hact : ∀ (toks : List Spec.Tok) (p q a b : Nat) (m : Spec.PTree Spec.Value) (e : Spec.Node)
      (gs : List Spec.Node), QS m e →
      Spec.pythonGrammar.action (specSrc src) toks R p q (.alt 0 (.seq [.tok a, m, .val (.nodes gs), .tok b])) =
        .node (.ext kind (e :: gs) (Spec.extra toks p q)))
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit R seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hE : ∀ e : Usize, e.val = pos.val + 1 → e.val < toks.val.length →
      AltSpec toks src seeds e fE x (fun n => cx (specSrc src) (specToks toks) e.val n I) f
        (fun nodes t hit => ∃ v, QS t v ∧ Means nodes hit.value v))
    (hC : ListSpec toks src .for_if_clauses comprehension.parse_for_if_clauses x) :
    AltSpec toks src seeds pos (compBody kO kC fE mk) x
      (fun n => cx (specSrc src) (specToks toks) pos.val n (compAltS2 kO kC I)) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold compBody
  step with at_kind_spec s pos kO hkO as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val kO ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk hOne
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx (specSrc src) (specToks toks) pos.val n (compAltS2 kO kC I)) = fun n =>
        (cx (specSrc src) (specToks toks) (pos.val + 1) n I).bind
          (kont (specSrc src) (specToks toks) n [.ref .for_if_clauses, .tok kC] [.tok pos.val]) := by
      funext n
      show SQ _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_gen _ _ n _ hI]
      rfl
    rw [hF]
    step with hE i hi' (by rw [hi]; exact hnext) s hg hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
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
        exact ⟨g1, g2, trivial, trivial, trivial, agree_exit (fun _ => rfl) (fun _ => rfl) g6 (by simp [resErr])⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, g5, agree_exit (fun _ => rfl) (fun _ => rfl) g6 (by simp)⟩
      | some elt =>
        simp only []
        obtain ⟨g5a, g5b⟩ := g5
        obtain ⟨t, hev, v, hQS, hmv⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        have hel : elt.«end».val < toks.val.length := solidEnd_lt he g4
        step with hC seeds s1 elt.«end» he (SeedsFit.later hfit (by scalar_tac)) g1 hel
          (by rw [g2.1]; exact hml) g5a g5b as ⟨r2, s2, kk⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := kk
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            exact ⟨c1, g2.trans c2, trivial, trivial, trivial,
              agree_afterE _ _ _ _ _ _ _ _ _ _ hev (lc_err toks src _ _ _ _ hf _ _ _ _ c6)⟩
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
              ev_afterE _ _ _ _ _ _ _ _ _ hev (lc_none toks src _ _ _ _ c6)⟩
          | some clauses =>
            simp only []
            obtain ⟨vs, hsc, hmc⟩ := c6
            obtain ⟨d1, d2, d3, d4⟩ := c3
            step with at_kind_spec s2 clauses.«end» kC hkC as ⟨b1, hb1⟩
            split
            · rename_i hbb1
              obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
              have hk1' := kindAt_of_at toks s2 clauses.«end».val kC c1.1 hlt1 hk1
              have hlt1' : clauses.«end».val < toks.val.length := by rw [← c1.1]; exact hlt1
              have hkt : (toks.val[clauses.«end».val]).kind = kC := by
                have := c1.1
                subst this
                exact hk1
              step with comp_tail_spec toks hr mk kind hmean s2 elt.value clauses.value pos clauses.«end» c1
                (by scalar_tac) hlt1' v vs (hmv.grow c2.2) hmc as ⟨r3, s3, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean'⟩
              · exact ⟨f1, (g2.trans c2).trans f2, trivial, trivial, trivial, hbig⟩
              · have e0 : i2.val - 1 = clauses.«end».val := by scalar_tac
                refine ⟨f1, (g2.trans c2).trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩,
                  ⟨by scalar_tac, by scalar_tac, ?_⟩,
                  ⟨by rw [f3]; exact MemoCorrect.grow c5 f2.2, by rw [f3]; exact c7⟩,
                  .seq [.tok pos.val, t, .val (.nodes vs), .tok clauses.«end».val], ?_, ?_⟩
                · simp only [e0, hkt, hlay]
                · exact ev_afterE _ _ _ _ _ _ _ _ _ hev (lc_yes toks src .for_if_clauses _ _ vs _ _ _ hsc
                    (fun n => by simp [SQ_tok, hk1', SQ_nil, hi2]))
                · refine ⟨_, hact _ _ _ _ _ _ _ _ hQS, ?_⟩
                  rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                    (by simp only [e0, hkt, hlay])]
                  simpa only [e0] using hmean'
            · rename_i hbb1
              have hk1' := kindAt_of_not_at toks s2 clauses.«end».val kC c1.1 (fun h => hbb1 (hb1.mpr h))
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
              exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
                ev_afterE _ _ _ _ _ _ _ _ _ hev (lc_yes toks src .for_if_clauses _ _ vs _ _ _ hsc
                  (fun n => by simp [SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val kO ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, compAltS2, Spec.exec, Spec.execSeq, hk'])⟩

theorem comp_raw_step2 (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (R : Spec.Rule) (I : Spec.Peg Spec.Rule) (hI : I.isCut = false) (kO kC : token.TokenKind) (fE : RuleFn)
    (mk : tree.NodeId → tree.NodeList → tree.NodeKind) (kind : String)
    (QS : Spec.PTree Spec.Value → Spec.Node → Prop)
    (hkO : ∀ k', k'.read_discriminant = kO.read_discriminant ↔ k' = kO)
    (hkC : ∀ k', k'.read_discriminant = kC.read_discriminant ↔ k' = kC)
    (hOne : kO ≠ .EndOfFile) (hlay : Spec.isLayoutKind kC = false)
    (hmean : ∀ (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
      (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat),
      id.val = l.nodes.length → slice l.lists nl.start.val nl.len.val = some ids →
      meaning l k e = some a → ids.mapM (meaning l k) = some vs →
      Means (l.push ⟨mk e nl, range⟩) id (.ext kind (a :: vs) (specSpan range)))
    (hact : ∀ (toks : List Spec.Tok) (p q a b : Nat) (m : Spec.PTree Spec.Value) (e : Spec.Node)
      (gs : List Spec.Node), QS m e →
      Spec.pythonGrammar.action (specSrc src) toks R p q (.alt 0 (.seq [.tok a, m, .val (.nodes gs), .tok b])) =
        .node (.ext kind (e :: gs) (Spec.extra toks p q)))
    (hleft : Spec.pythonGrammar.leftRec R = false)
    (hbody : Spec.pythonGrammar.body R = .choice ([] ++ [compAltS2 kO kC I]))
    (x : Usize)
    (hE' : ∀ (seeds : Seeds) (pos e : Usize) (f : Nat), EndsEof toks → f ≤ x.val / 2 → SeedsFit R seeds pos.val →
      e.val = pos.val + 1 → e.val < toks.val.length →
      AltSpec toks src seeds e fE x (fun n => cx (specSrc src) (specToks toks) e.val n I) f
        (fun nodes t hit => ∃ v, QS t v ∧ Means nodes hit.value v))
    (hC : ListSpec toks src .for_if_clauses comprehension.parse_for_if_clauses x) :
    RawSpec toks src R (compBody kO kC fE mk) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds R _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec toks src seeds pos x _ _ _ 0 _
      (comp_alt2 toks src seeds R I hI kO kC fE mk kind QS hkO hkC hOne hlay hmean hact pos x _ (by scalar_tac)
        hfit he hp hr (fun e h1 h2 => hE' seeds pos e _ he (by scalar_tac) hfit h1 h2) hC))
  rw [chain_run _ _ R pos.val [] (compAltS2 kO kC I) hleft hbody n]
  rfl


theorem ref_alt_node (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (he : EndsEof toks) (hfit : SeedsFit N seeds pos.val) (hp : pos.val < toks.val.length)
    (hT : RuleSpec toks src N fN y) :
    AltSpec toks src seeds pos fN y (fun n => cx (specSrc src) (specToks toks) pos.val n (.ref N)) f
      (fun nodes t hit => ∃ v, t = .val (.node v) ∧ Means nodes hit.value v) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agree_of_agrees (agrees_fuel_le _ _ N _ _ hf _ c6)
    (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩)
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

theorem nf_alt_q (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (N : Spec.Rule) (fN : RuleFn) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (pos y : Usize) (f : Nat) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2) (hT : RuleSpec toks src N fN y) :
    AltSpec toks src seeds pos (notFollowedFn k fN) y
      (fun n => cx (specSrc src) (specToks toks) pos.val n (.seq [.ref N, .notAhead (.tok k)])) f
      (fun nodes t hit => ∃ v, t = .seq [.val (.node v), .empty] ∧ Means nodes hit.value v) := by
  intro s hg hml hm hms
  have hF : (fun n => cx (specSrc src) (specToks toks) pos.val n (.seq [.ref N, .notAhead (.tok k)])) =
      fun n => (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] pos.val N).bind
        (nfK (specToks toks) k) := funext (fun n => nf_eq _ _ pos.val n N k)
  rw [hF]
  unfold notFollowedFn
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAg := agrees_fuel_le _ _ N _ _ hf _ g6
  have hAA := agree_of_agrees hAg (Q := fun _ _ => True) (fun _ _ _ => trivial)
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
        show ((Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] pos.val N).bind _) = none
        rw [show Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] pos.val N = none from hAA]
        rfl
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      step with at_kind_spec s1 hit.«end» k hk as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val k g1.1 hlt hkk
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, nfK, hk']))⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val k g1.1 (fun h => hb (hbb.mpr h))
        simp only [WP.spec_ok]
        refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, .seq [.val (.node v), .empty], ?_, ⟨v, rfl, hmv⟩⟩
        exact eventually_bind hev (eventually_const (fun n => by simp [resOf, nfK, hk']))

theorem cx_genElem (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    cx src toks p n genElem =
      (cx src toks p n (.ref .assignment_expression)).bind (chooseNext 0
        ((cx src toks p n (.seq [.ref .expression, .notAhead (.tok .ColonEqual)])).bind
          (chooseNext 1 (some .fail)))) := by
  unfold cx genElem
  simp only [Spec.exec]
  exact execChoice_chain (R := Spec.Rule) (V := Spec.Value) src toks _ []
    (Spec.Peg.seq [Spec.Peg.ref Spec.Rule.expression, Spec.Peg.notAhead (Spec.Peg.tok token.TokenKind.ColonEqual)]) p
    [Spec.Peg.ref Spec.Rule.assignment_expression] 0

theorem genexp_element_eq : expression.genexp_element =
    orElse expression.parse_assignment_expression (notFollowedFn .ColonEqual expression.parse_expression) := by
  funext src s pos x
  unfold expression.genexp_element orElse notFollowedFn expression.expression_without_walrus
  rfl

theorem agree_mono_q {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agree F f Q L r) (hq : ∀ t hit, Q t hit → Q' t hit) : Agree F f Q' L r := by
  match r, h with
  | .Ok none, h => exact h
  | .Ok (some hit), ⟨t, ev, hq0⟩ => exact ⟨t, ev, hq _ _ hq0⟩
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact h
  | .Err .TooLarge, h => exact h

theorem altSpec_mono_q (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q1 Q2 : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (h : AltSpec toks src seeds pos g x F f Q1) (hq : ∀ nodes t hit, Q1 nodes t hit → Q2 nodes t hit) :
    AltSpec toks src seeds pos g x F f Q2 := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6⟩
  exact ⟨c1, c2, c3, c4, c5, agree_mono_q c6 (fun t hit h => hq _ t hit h)⟩

def GQ (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, (t = .alt 0 (.val (.node v)) ∨ t = .alt 1 (.seq [.val (.node v), .empty])) ∧ Means nodes hit.value v

theorem genelem_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (e x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hfA : SeedsFit .assignment_expression seeds e.val) (hfE : SeedsFit .expression seeds e.val)
    (hp : e.val < toks.val.length)
    (hA : RuleSpec toks src .assignment_expression expression.parse_assignment_expression x)
    (hX : RuleSpec toks src .expression expression.parse_expression x) :
    AltSpec toks src seeds e expression.genexp_element x
      (fun n => cx (specSrc src) (specToks toks) e.val n genElem) f GQ := by
  rw [genexp_element_eq]
  have hF : (fun n => cx (specSrc src) (specToks toks) e.val n genElem) = fun n =>
      (cx (specSrc src) (specToks toks) e.val n (.ref .assignment_expression)).bind (chooseNext 0
        ((cx (specSrc src) (specToks toks) e.val n
          (.seq [.ref .expression, .notAhead (.tok .ColonEqual)])).bind (chooseNext 1 (some .fail)))) :=
    funext (fun n => cx_genElem _ _ e.val n)
  rw [hF]
  exact orElse_spec toks src seeds e x _ _ _ _ f 0 GQ
    (cx_mono (specSrc src) (specToks toks) e.val (.ref .assignment_expression))
    (altSpec_mono_q toks src seeds e _ x _ f _ _
      (ref_alt_node toks src seeds .assignment_expression _ e x f hf he hfA hp hA)
      (fun nodes t hit ⟨v, ht, hm⟩ => ⟨v, Or.inl (by rw [ht]), hm⟩))
    (last_spec toks src seeds e x _ _ f 1 GQ
      (altSpec_mono_q toks src seeds e _ x _ f _ _
        (nf_alt_q toks src seeds .expression _ .ColonEqual kind_colon e x f hfE he hp hf hX)
        (fun nodes t hit ⟨v, ht, hm⟩ => ⟨v, Or.inr (by rw [ht]), hm⟩)))


def guardedGenexpElement : RuleFn := fun src s pos x => do
  let keyword ← argument.keyword_argument s pos x
  if keyword then noMatchFn src s pos x
  else expression.genexp_element src s pos x

theorem parse_genexp_eq : expression.parse_genexp = viaDescend
    (compBody .Lpar .Rpar guardedGenexpElement (fun e g => .Expr (.GeneratorExp e g))) := by
  funext src s pos x
  unfold expression.parse_genexp viaDescend compBody compTail guardedGenexpElement noMatchFn
  simp only [Std.bind_assoc]
  congr 1
  funext r
  congr 1
  funext cf
  cases cf with
  | Break _ => rfl
  | Continue val =>
    simp only []
    congr 1
    funext lpar
    split
    · congr 1
      funext i
      congr 1
      funext keyword
      split
      · simp [no_match, core.result.Result.Insts.CoreOpsTry.branch]
      · rfl
    · rfl

theorem genexp_means (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (he : meaning l k e = some a) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.GeneratorExp e nl), range⟩) id (.ext "GeneratorExp" (a :: vs) (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.GeneratorExp e nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.GeneratorExp e nl), range⟩) k a) ids vs hm
  have he' : meaning ⟨l.nodes ++ [⟨.Expr (.GeneratorExp e nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k e = some a :=
    meaning_le (View.Sub.push l ⟨.Expr (.GeneratorExp e nl), range⟩) k e a he
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', he']
  rfl

theorem genexp_action (toks : List Spec.Tok) (p q a b : Nat) (m : Spec.PTree Spec.Value)
    (e : Spec.Node) (gs : List Spec.Node)
    (h : m = .alt 0 (.val (.node e)) ∨ m = .alt 1 (.seq [.val (.node e), .empty])) :
    Spec.pythonGrammar.action src toks .genexp p q (.alt 0 (.seq [.tok a, m, .val (.nodes gs), .tok b])) =
      .node (.ext "GeneratorExp" (e :: gs) (Spec.extra toks p q)) := by
  rcases h with rfl | rfl <;>
    simp [grammar_action, Spec.spineAction, Spec.genexpAction]

theorem parse_genexp_step (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .assignment_expression expression.parse_assignment_expression c)
    (hX : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c)
    (hC : ∀ c, c.val + 1 = b.val →
      ListSpec toks src .for_if_clauses comprehension.parse_for_if_clauses c) :
    RuleSpec toks src .genexp expression.parse_genexp b := by
  rw [parse_genexp_eq]
  refine desc_rule_step toks src .genexp _ b ?_
  intro c hc seeds s pos he hfit hg hp hml hm hms
  have raw := comp_raw_step2 toks src hr .genexp genElem (by simp [genElem, Spec.Peg.isCut])
      .Lpar .Rpar expression.genexp_element (fun e g => .Expr (.GeneratorExp e g)) "GeneratorExp"
      (fun m e => m = .alt 0 (.val (.node e)) ∨ m = .alt 1 (.seq [.val (.node e), .empty]))
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) (by simp [Spec.isLayoutKind])
      genexp_means (fun toks p q a b m e gs h => genexp_action toks p q a b m e gs h)
      (by simp [grammar_leftRec, Spec.Rule.leftRecursive]) rfl c
      (fun seeds pos e f he hf hfit h1 h2 =>
        genelem_alt toks src seeds e c f hf he (SeedsFit.later hfit (by scalar_tac))
          (SeedsFit.later hfit (by scalar_tac)) h2 (hA c hc) (hX c hc))
      (hC c hc) seeds s pos he hfit hg hp hml hm hms
  obtain ⟨lpar, hl, hla⟩ := result_witness (at_kind_spec s pos .Lpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]))
  have hlen := hr.2.1
  obtain ⟨i, hi, hi'⟩ := result_witness (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  obtain ⟨keyword, hk, hka⟩ := result_witness (keyword_argument_spec s i c)
  unfold compBody at raw ⊢
  unfold guardedGenexpElement
  simp only [hl, hi, hk, bind_ok] at raw ⊢
  cases lpar
  · exact raw
  cases keyword
  · exact raw
  obtain ⟨hlt, hop⟩ := hla.mp rfl
  obtain ⟨_, hn, heq⟩ := hka rfl
  have hi1 : i.val = pos.val + 1 := hi'
  rw [hg.1, hi1] at hn heq
  have h := kindAt_of_at toks s pos.val .Lpar hg.1 hlt hop
  simp [noMatchFn, no_match, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
  exact ⟨hg, Grow.refl _, trivial, trivial, hm, KeywordArgument.generator h hn heq, hms⟩

end seedbed_python.parser
