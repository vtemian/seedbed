import Proofs.Parser.BoolOp
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem optional_comma (s : Parser) (e : Usize) :
    optional s e .Comma ⦃ q =>
      (q.val = e.val + 1 ∧ ∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Comma) ∨
      (q = e ∧ ¬ ∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Comma) ⦄ := by
  unfold optional
  step with at_kind_spec s e .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    step as ⟨i, hi⟩
    left
    exact ⟨hi, hbb.mp hb⟩
  · rename_i hb
    simp only [WP.spec_ok, true_and]
    right
    exact fun h => hb (hbb.mpr h)

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem sq_opt_tok (n : Nat) (k : token.TokenKind) (acc : List (Spec.PTree Spec.Value)) (e : Nat) :
    SQ st src toks n [.opt (.tok k)] acc e =
      if Spec.kindAt toks e = some k then some (.ok (.seq (acc ++ [.opt (some (.tok e))])) (e + 1))
      else some (.ok (.seq (acc ++ [.opt none])) e) := by
  simp only [SQ, Spec.execSeq, Spec.exec]
  split <;> simp [Spec.optRes]

end

def plusKR (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => SQ st src toks n rest (acc ++ [t]) q
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_plus_rest (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.plus (preAlt k N) :: rest) acc q =
      ((Spec.iterate (StepF st src toks k N n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusKR st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl]
  congr 1
  funext res
  cases res <;> simp [plusKR, SQ, Spec.Peg.isCut]


theorem iterate_list_end {V : Type} (stp : Nat → Option (Spec.Res V)) :
    ∀ (k e : Nat) (acc l : List (Spec.PTree V)) (e' : Nat),
      Spec.iterate stp k e acc = some (.ok (.list l) e') → (l = acc ∧ e' = e) ∨ acc.length < l.length := by
  intro k
  induction k with
  | zero => intro e acc l e' h; simp [Spec.iterate] at h
  | succ k ih =>
    intro e acc l e' h
    simp only [Spec.iterate] at h
    cases hs : stp e with
    | none => simp [hs] at h
    | some res =>
      cases res with
      | ok t q =>
        simp only [hs, Option.bind_some] at h
        split at h
        · rcases ih q (acc ++ [t]) l e' h with ⟨h1, h2⟩ | h1
          · right; subst h1; simp
          · right; simp at h1; scalar_tac
        · simp only [Option.some.injEq, Spec.Res.ok.injEq, Spec.PTree.list.injEq] at h
          left; exact ⟨h.1.symm, h.2.symm⟩
      | error => simp [hs] at h
      | fail =>
        simp only [hs, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq, Spec.PTree.list.injEq] at h
        left; exact ⟨h.1.symm, h.2.symm⟩
      | cutFail =>
        simp only [hs, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq, Spec.PTree.list.injEq] at h
        left; exact ⟨h.1.symm, h.2.symm⟩

theorem iterAns_nil_end (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (e e' : Nat)
    (h : IterAns (StepF st src toks k N) toks.val.length [] e (.ok (.list []) e')) : e' = e := by
  obtain ⟨n₀, hn⟩ := h
  have h1 := hn n₀ (toks.val.length - e + 1) (Nat.le_refl _) (Nat.lt_succ_self _)
  rcases iterate_list_end _ _ _ _ _ _ h1 with ⟨-, h2⟩ | h2
  · exact h2
  · exact absurd h2 (by simp)

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
  (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
  (acc : List (Spec.PTree Spec.Value))

theorem plusR_fail (q e : Nat)
    (h : IterAns (StepF st src toks k N) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (preAlt k N) :: rest) acc q) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_rest, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusKR]

theorem plusR_ok (q e : Nat) (a : Spec.PTree Spec.Value) (rs : List (Spec.PTree Spec.Value))
    {x : Spec.Res Spec.Value}
    (h : IterAns (StepF st src toks k N) toks.val.length [] q (.ok (.list (a :: rs)) e))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list (a :: rs)]) e) x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (preAlt k N) :: rest) acc q) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_rest, hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Spec.plusRes, Option.map_some, Option.bind_some, plusKR]
  exact hm n (by scalar_tac)

theorem plusR_error (q : Nat) (h : IterAns (StepF st src toks k N) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (preAlt k N) :: rest) acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_rest, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusKR]

theorem plusR_none (q f : Nat) (h : IterNone (StepF st src toks k N) f [] q) :
    SQ st (specSrc src) (specToks toks) f (.plus (preAlt k N) :: rest) acc q = none := by
  rw [sq_plus_rest, h (toks.val.length + 1)]
  rfl

end

theorem opt_comma_ev (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (acc : List (Spec.PTree Spec.Value)) (e e2 : Nat)
    (h : (Spec.kindAt toks e = some .Comma ∧ e2 = e + 1) ∨ (Spec.kindAt toks e ≠ some .Comma ∧ e2 = e)) :
    ∃ o, Eventually (fun n => SQ st src toks n [.opt (.tok .Comma)] acc e) (.ok (.seq (acc ++ [.opt o])) e2) := by
  rcases h with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · exact ⟨some (.tok e), eventually_const (fun n => by rw [sq_opt_tok]; simp [hk])⟩
  · exact ⟨none, eventually_const (fun n => by rw [sq_opt_tok]; simp [hk])⟩

theorem optional_comma_post (toks : alloc.vec.Vec token.Token) (s : Parser) (he : EndsEof toks)
    (ht : s.tokens = toks) (e e2 : Usize) (hse : SolidEnd toks e.val) (hel : e.val ≤ toks.val.length)
    (h : (e2.val = e.val + 1 ∧ ∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Comma) ∨
      (e2 = e ∧ ¬∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Comma)) :
    SolidEnd toks e2.val ∧ e2.val ≤ toks.val.length ∧ e.val ≤ e2.val ∧
      ((Spec.kindAt (specToks toks) e.val = some .Comma ∧ e2.val = e.val + 1) ∨
        (Spec.kindAt (specToks toks) e.val ≠ some .Comma ∧ e2 = e)) := by
  rcases h with ⟨h1, hlt, hk⟩ | ⟨h1, hn⟩
  · have hk' := kindAt_of_at toks s e.val .Comma ht hlt hk
    have hnx := next_lt_at he ht hlt hk (by simp)
    have hidx : e2.val - 1 = e.val := by scalar_tac
    subst ht
    refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac, by scalar_tac, Or.inl ⟨hk', h1⟩⟩
    simp only [hidx, hk, Spec.isLayoutKind]
  · have h1v : e2.val = e.val := by rw [h1]
    refine ⟨by rw [h1v]; exact hse, by rw [h1v]; exact hel, by rw [h1v], Or.inr ⟨?_, h1⟩⟩
    exact kindAt_of_not_at toks s e.val .Comma ht hn

theorem tuple_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (ids : List tree.NodeId)
    (vs : List Spec.Node) (range : text.TextRange) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.Tuple nl .Load), range⟩) id (.tuple vs .Load (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Tuple nl .Load), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.Tuple nl .Load), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', Option.map_some]

end seedbed_python.parser
