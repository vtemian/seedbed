import Proofs.Parser.AssignmentScan
import Proofs.Parser.AssignmentName
import Proofs.Parser.AssignmentOp
import Proofs.Parser.CmpLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def StepT (src : Slice U8) (toks : alloc.vec.Vec token.Token) :
    Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => cx (specSrc src) (specToks toks) e n assignItem

inductive CollectsT (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsT vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {k : Nat} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → CollectsT vw ids acc →
      CollectsT vw (id :: ids) (.seq [.val (.node v), .tok k] :: acc)

theorem CollectsT.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsT vw ids acc) (hs : vw.Sub vw') : CollectsT vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsT.nil_iff {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsT vw ids acc) : ids = [] ↔ acc = [] := by
  cases h <;> simp

theorem CollectsT.mapM {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsT vw ids acc) :
    ∃ k, ∀ k', k ≤ k' → ids.mapM (meaning vw k') = some (Spec.firsts acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons hm _ ih =>
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun k' hk' => ?_⟩
    have h1 := meaning_le_gen (View.Sub.refl _) k1 k' (by scalar_tac) _ _ hk1
    simp only [List.mapM_cons, h1, hk2 k' (by scalar_tac), Spec.firsts]
    rfl

theorem CollectsT.append {vw : View} {ids1 ids2 : List tree.NodeId} {acc1 acc2 : List (Spec.PTree Spec.Value)}
    (h1 : CollectsT vw ids1 acc1) (h2 : CollectsT vw ids2 acc2) :
    CollectsT vw (ids1 ++ ids2) (acc1 ++ acc2) := by
  induction h1 with
  | nil => exact h2
  | cons hm _ ih => exact .cons hm ih

section
variable (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem stepT_unfold (n e : Nat) :
    StepT src toks n e = SQ (specSrc src) (specToks toks) n [.ref .star_targets, .tok .Equal] [] e := rfl

theorem stepT_ok (e e2 : Nat) (tv : Spec.Node)
    (hsa : SpecAns (specSrc src) (specToks toks) .star_targets e (.matched (.node tv) e2))
    (hk : Spec.kindAt (specToks toks) e2 = some .Equal) :
    Eventually (fun n => StepT src toks n e) (.ok (.seq [.val (.node tv), .tok e2]) (e2 + 1)) :=
  lift_ref_tok_ev (specSrc src) (specToks toks) .star_targets .Equal [] [] e e2 (.val (.node tv))
    (ev_run hsa) hk (eventually_const (fun _ => rfl))

theorem stepT_no (e e2 : Nat) (tv : Spec.Node)
    (hsa : SpecAns (specSrc src) (specToks toks) .star_targets e (.matched (.node tv) e2))
    (hk : Spec.kindAt (specToks toks) e2 ≠ some .Equal) :
    Eventually (fun n => StepT src toks n e) .fail :=
  lift_ref_no (specSrc src) (specToks toks) .star_targets .Equal [] [] e e2 (.val (.node tv))
    (ev_run hsa) hk

theorem stepT_fail (e : Nat) (a : SpecAns (specSrc src) (specToks toks) .star_targets e .noMatch) :
    Eventually (fun n => StepT src toks n e) .fail := by
  simp only [stepT_unfold, SQ_ref]
  exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [resOf, kont]))

theorem stepT_error (e : Nat) (a : SpecAns (specSrc src) (specToks toks) .star_targets e .error) :
    Eventually (fun n => StepT src toks n e) .error := by
  simp only [stepT_unfold, SQ_ref]
  exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [resOf, kont]))

theorem stepT_none (f e : Nat)
    (a : Spec.parseRule Spec.pythonGrammar (specSrc src) (specToks toks) f .star_targets e = none) :
    StepT src toks f e = none := by
  simp only [stepT_unfold, SQ_ref]
  rw [run_none_of_parseRule a]
  rfl

end

theorem solidEnd_succ (toks : alloc.vec.Vec token.Token) (e : Nat) (k : token.TokenKind)
    (hk : Spec.kindAt (specToks toks) e = some k) (hl : Spec.isLayoutKind k = false) :
    SolidEnd toks (e + 1) := by
  rw [kindAt_specToks] at hk
  have hlt : e < toks.val.length := by
    by_contra hc
    simp [List.getElem?_eq_none (by scalar_tac : toks.val.length ≤ e)] at hk
  simp only [List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hk
  refine ⟨by scalar_tac, by simp; exact hlt, ?_⟩
  simp only [Nat.add_sub_cancel, hk]
  exact hl

def RepPostT (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (q : Sequence) (acc : List (Spec.PTree Spec.Value)) (s' : Parser) :
    core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ (ids = [] → q'.«end».val = q.«end».val) ∧
        (ids ≠ [] → q.«end».val < q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
          q'.«end».val < toks.val.length) ∧
        CollectsT (viewOf s') ids acc' ∧
        IterAns (StepT src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepT src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepT src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_target_loop_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit Spec.Rule.star_targets seeds e)
    (hS : RuleSpec toks src Spec.Rule.star_targets target.parse_star_targets y) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → q.«end».val < toks.val.length →
      SeqOk toks q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      statement.repeat_assigned_target_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostT toks src seeds f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    unfold statement.repeat_assigned_target_loop
    step with no_assignment_marker_spec s q.«end» y as ⟨skip, hskip⟩
    rw [hgd.1] at hskip
    split
    · rename_i h
      simp only [WP.spec_ok]
      refine ⟨hgd, Grow.refl _, hq, Nat.le_refl _, hm, hms, [], [], by simp, fun _ => rfl,
        fun h => absurd rfl h, .nil, ?_⟩
      rw [List.append_nil]
      exact iterAns_fail (StepT src toks) ⟨_, AssignmentBoundary.item_fails (specSrc src)
        (specToks toks) q.«end».val (by simp [specToks]; scalar_tac) (hskip h)⟩
    step with hS seeds s q.«end» he (hfitE q.«end».val hpe) hgd hlt hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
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
        refine ⟨a1, a2, ?_⟩
        cases e with
        | InvalidSyntax o => exact iterAns_error _ (stepT_error src toks _ a6)
        | TooDeep o =>
          exact iterNone_here _ (stepT_none src toks _ _ (parseRule_none_le _ _ hf a6))
        | TooLarge => exact a6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        refine ⟨a1, a2, hq, Nat.le_refl _, a5, a7, [], [], by simp, fun _ => rfl, fun h => absurd rfl h, .nil, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepT src toks) (stepT_fail src toks _ a6)
      | some hit =>
        simp only []
        obtain ⟨tv, hsa, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        have hlt' : q.«end».val < hit.«end».val :=
          specAns_adv _ _ .star_targets q.«end».val _ _ rfl (by simp [specToks]; scalar_tac) hsa
        step with at_kind_spec s1 hit.«end» .Equal (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
          as ⟨b, hb⟩
        split
        · rename_i hbb
          obtain ⟨hlt2, hk⟩ := hb.mp hbb
          have hk' := kindAt_of_at toks s1 hit.«end».val .Equal a1.1 hlt2 hk
          have hnext := next_lt_at he a1.1 hlt2 hk (by simp)
          have hev : Eventually (fun n => StepT src toks n q.«end».val)
              (.ok (.seq [.val (.node tv), .tok hit.«end».val]) (hit.«end».val + 1)) :=
            stepT_ok src toks _ _ tv hsa hk'
          step as ⟨items1, hitems1⟩
          step as ⟨i, hi⟩
          have hi' : i.val = hit.«end».val + 1 := hi
          have hev' : Eventually (fun n => StepT src toks n q.«end».val)
              (.ok (.seq [.val (.node tv), .tok hit.«end».val]) i.val) := by rw [hi']; exact hev
          have hsol : SolidEnd toks i.val := by
            rw [hi']; exact solidEnd_succ toks _ _ hk' (by simp [Spec.isLayoutKind])
          step with ih s1 ⟨items1, i⟩ (acc ++ [.seq [.val (.node tv), .tok hit.«end».val]])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold SeqOk; simp only [hitems1, List.length_append, List.length_singleton]; exact ⟨by scalar_tac, by scalar_tac⟩)
            a1 (by rw [a2.1]; exact hml) a5 a7 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, ids, acc', c6, c9, c7, c8, c10⟩ =>
            simp only [] at c1 c2 c3 c4 c6 c9 c7 c10
            refine ⟨c1, by scalar_tac, c3, c4, hit.value :: ids,
              .seq [.val (.node tv), .tok hit.«end».val] :: acc', ?_, fun h => absurd h (by simp), ?_,
              .cons (hmv.grow f2.2) c8, ?_⟩
            · rw [c6, hitems1]
              simp
            · intro _
              refine ⟨by scalar_tac, ?_, ?_⟩
              · by_cases hids : ids = []
                · have := c9 hids
                  rw [this]; exact hsol
                · exact (c7 hids).2.1
              · by_cases hids : ids = []
                · have := c9 hids
                  rw [this]; scalar_tac
                · exact (c7 hids).2.2
            · have e : acc ++ [Spec.PTree.seq [.val (.node tv), .tok hit.«end».val]] ++ acc' =
                  acc ++ Spec.PTree.seq [.val (.node tv), .tok hit.«end».val] :: acc' := by simp
              rw [e] at c10
              exact iterAns_next _ hev' (by scalar_tac) (by scalar_tac) c10
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' (by scalar_tac) (by scalar_tac) c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (cx_mono (specSrc src) (specToks toks) q.«end».val assignItem) hev'
              (by scalar_tac) c
          | .Err .TooLarge, c => exact c
        · rename_i hbb
          have hk' := kindAt_of_not_at toks s1 hit.«end».val .Equal a1.1 (fun h => hbb (hb.mpr h))
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, a5, a7, [], [], by simp, fun _ => rfl,
            fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_fail (StepT src toks) (stepT_no src toks _ _ tv hsa hk')

end seedbed_python.parser
