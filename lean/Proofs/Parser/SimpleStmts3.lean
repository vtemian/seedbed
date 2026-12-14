import Proofs.Parser.SimpleStmts2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem gatherV_err (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop} {e : error.ParseError}
    {Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (h : Agree (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) f Q2 L (.Err e)) :
    AgreeV (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) f Q L
      (.Err e) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e1]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [AgreeV, Agree] at h ⊢; simp [h]
  | TooLarge => exact h

theorem gatherV_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (h : Agree (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) f Q2 L (.Ok none)) :
    AgreeV (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) f Q L
      (.Ok none) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e1]
  exact eventually_bind h (eventually_const (fun n => rfl))

def gatherTail : List (Spec.Peg Spec.Rule) := [.opt (.tok .Semi), .tok .Newline]

theorem simple_stmts_gathered_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .simple_stmt seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .simple_stmt statement.parse_simple_stmt y) :
    AltSpecV st toks src seeds pos statement.simple_stmts_gathered y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n gatherPeg) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .simple_stmts pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold statement.simple_stmts_gathered
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .simple_stmt _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      exact gatherV_err st src _ .Semi .simple_stmt _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, gatherV_none st src _ .Semi .simple_stmt _ _ _ _ hAA⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with gather_step st toks src seeds hr .SemiSimpleStmt (tokThen .Semi statement.parse_simple_stmt)
        .Semi .simple_stmt y f first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt st toks src seeds .Semi .simple_stmt statement.parse_simple_stmt e y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hS) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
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
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o => exact gatherR_error st src _ .Semi .simple_stmt _ _ _ _ _ hev b3
          | TooDeep o => exact gatherR_none st src _ .Semi .simple_stmt _ _ f _ _ _ hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have ht2 := b1.1
        step with optional_semi s2 val1.«end» as ⟨e2, he2⟩
        obtain ⟨o1, o2, o3, o4⟩ := optional_semi_post toks s2 he ht2 val1.«end» e2 c3 c1.1 he2
        step with at_kind_spec s2 e2 .Newline
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
        have hlen := iterAns_len _ _ _ _ _ _ c8
        have hcl := collects_length c7
        simp only [List.length_cons, List.length_map] at hlen
        split
        · rename_i hb
          obtain ⟨hlt2, hkk2⟩ := hbb.mp hb
          have hk2 := kindAt_of_at toks s2 e2.val .Newline ht2 hlt2 hkk2
          have hnx := next_lt_at he ht2 hlt2 hkk2 (by simp)
          step as ⟨i, hi⟩
          step*
          subst r2_post
          have hrest : ∃ o j, Eventually (fun n => SQ st (specSrc src) (specToks toks) n
              [.opt (.tok .Semi), .tok .Newline] ([] ++ [.list (.val (.node av) :: acc'.map gUnwrap)]) val1.«end».val)
              (.ok (.seq [.list (.val (.node av) :: acc'.map gUnwrap), .opt o, .tok j]) i.val) := by
            rcases o4 with ⟨hk, hee⟩ | ⟨hk, hee⟩
            · have hk2' : Spec.kindAt (specToks toks) (val1.«end».val + 1) = some .Newline := by
                rw [← hee]; exact hk2
              exact ⟨some (.tok val1.«end».val), val1.«end».val + 1,
                eventually_const (fun n => by rw [sq_semi_newline]; simp [hk, hk2', hi, hee])⟩
            · have hv : e2.val = val1.«end».val := by rw [hee]
              have hk2' : Spec.kindAt (specToks toks) val1.«end».val = some .Newline := by rw [← hv]; exact hk2
              exact ⟨none, val1.«end».val,
                eventually_const (fun n => by rw [sq_semi_newline]; simp [hk2', hi, hv])⟩
          obtain ⟨o, j, hrest⟩ := hrest
          have hgA : AltPostV st toks src seeds pos (fun n => cx st (specSrc src) (specToks toks) pos.val n gatherPeg)
              f (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .simple_stmts pos.val nodes (.alt 1 t) hit) s
              (core.result.Result.Ok (some ⟨val1.items, i⟩)) s2 := by
            refine ⟨b1, g2.trans b2, ⟨by scalar_tac, by scalar_tac, Or.inl ?_, ?_⟩, ?_, ⟨c4, c5⟩,
              .seq [.list (.val (.node av) :: acc'.map gUnwrap), .opt o, .tok j],
              gatherR_ok st src toks .Semi .simple_stmt _ _ _ _ _ _ _ hev c8 hrest,
              Spec.nodesOf (.val (.node av) :: acc'.map gUnwrap), ?_, ?_⟩
            · simp only [c6, List.length_cons, hcl]
              scalar_tac
            · intro id hid
              simp only [c6, List.mem_cons] at hid
              rcases hid with rfl | hid
              · exact Nat.lt_of_lt_of_le g33 (b2.2.1.length_le)
              · exact collects_lt c7 id hid
            · refine ⟨by scalar_tac, by scalar_tac, ?_⟩
              have : i.val - 1 = e2.val := by scalar_tac
              have hkk2' : (toks.val[e2.val]'(by scalar_tac)).kind = .Newline := by
                have h0 := hkk2
                simp only [ht2] at h0
                exact h0
              simp only [this, hkk2']
              simp
            · exact (simple_stmts_actions st _ pos.val _).2 _ o j
            · simp only [c6, collects_nodesOf c7, Spec.nodesOf]
              exact meansAll_cons (hmv.grow b2.2) c7
          exact hgA
        · rename_i hb
          step*
          subst r2_post
          have hk2 := kindAt_of_not_at toks s2 e2.val .Newline ht2 (fun h => hb (hbb.mpr h))
          have hrest : Eventually (fun n => SQ st (specSrc src) (specToks toks) n
              [.opt (.tok .Semi), .tok .Newline] ([] ++ [.list (.val (.node av) :: acc'.map gUnwrap)]) val1.«end».val)
              .fail := by
            rcases o4 with ⟨hk, hee⟩ | ⟨hk, hee⟩
            · have hk2' : Spec.kindAt (specToks toks) (val1.«end».val + 1) ≠ some .Newline := by
                rw [← hee]; exact hk2
              exact eventually_const (fun n => by rw [sq_semi_newline]; simp [hk, hk2'])
            · have hv : e2.val = val1.«end».val := by rw [hee]
              have hk2' : Spec.kindAt (specToks toks) val1.«end».val ≠ some .Newline := by rw [← hv]; exact hk2
              exact eventually_const (fun n => by rw [sq_semi_newline]; simp [hk, hk2'])
          exact ⟨b1, g2.trans b2, trivial, trivial, ⟨c4, c5⟩,
            gatherR_ok st src toks .Semi .simple_stmt _ _ _ _ _ _ _ hev c8 hrest⟩

end seedbed_python.parser
