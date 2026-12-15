import Proofs.Parser.PatClassHead
import Proofs.Parser.PatMapAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem disc_rpar : ∀ k', k'.read_discriminant = token.TokenKind.Rpar.read_discriminant ↔
    k' = token.TokenKind.Rpar := fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]

theorem disc_lpar : ∀ k', k'.read_discriminant = token.TokenKind.Lpar.read_discriminant ↔
    k' = token.TokenKind.Lpar := fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]

theorem classnode_extra (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (pos e i2 : Usize) (hi2 : i2.val = e.val + 1) (cls : tree.NodeId)
    (arguments : pattern.ClassArguments) (hg : Good toks s1) (hpe : pos.val ≤ e.val)
    (hel : e.val < toks.val.length) (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false)
    (cn : Spec.Node) (pn vn : List Spec.Node) (kn : List (Option Spec.Node))
    (hc : Means (viewOf s1) cls cn) (hmp : MeansAll (viewOf s1) arguments.patterns.val pn)
    (hmk : MeansOAll (viewOf s1) arguments.keywords.1.val kn)
    (hmv : MeansAll (viewOf s1) arguments.keywords.2.val vn)
    (hn : ∀ k ∈ kn, ∃ nm, k = some (.name .Load nm)) :
    pattern.class_node s1 pos i2 cls arguments ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchClass cn pn (Spec.keywordNames kn) vn
          (Spec.extra (specToks toks) pos.val (e.val + 1)))) ⦄ := by
  step with class_node_spec toks hr s1 pos i2 cls arguments hg (by scalar_tac) (by scalar_tac) cn pn vn kn
    hc hmp hmk hmv hn as ⟨r, s', b1, b2, b3, b4⟩
  refine ⟨b1, b2, b3, ?_⟩
  rcases b4 with hb | ⟨id, hr', hid, hm⟩
  · exact Or.inl hb
  · refine Or.inr ⟨id, i2, hr', hi2, hid, ?_⟩
    have hp1 : i2.val - 1 = e.val := by scalar_tac
    have hex := extra_range toks pos.val (e.val + 1) (by scalar_tac) (by scalar_tac) (by scalar_tac)
      (by simp only [Nat.add_sub_cancel]; exact hkind)
    rw [hex]
    simp only [hp1] at hm
    exact hm

def closeS (s1 : Parser) (pos : Usize) (cls : tree.NodeId) (a : Usize)
    (arguments : pattern.ClassArguments) : Result AltOut :=
  optS s1 a token.TokenKind.Comma (fun e =>
    tokS s1 e token.TokenKind.Rpar (do
      let i ← e + 1#usize
      pattern.class_node s1 pos i cls arguments))

theorem close_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (s1 : Parser) (hg : Good toks s1) (hr : Room toks) (he : EndsEof toks)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) (a : Usize) (hpa : pos.val ≤ a.val)
    (cls : tree.NodeId) (arguments : pattern.ClassArguments) (acc : List (Spec.PTree Spec.Value))
    (cn : Spec.Node) (pn vn : List Spec.Node) (kn : List (Option Spec.Node))
    (hc : Means (viewOf s1) cls cn) (hmp : MeansAll (viewOf s1) arguments.patterns.val pn)
    (hmk : MeansOAll (viewOf s1) arguments.keywords.1.val kn)
    (hmv : MeansAll (viewOf s1) arguments.keywords.2.val vn)
    (hn : ∀ k ∈ kn, ∃ nm, k = some (.name .Load nm))
    (hQ : ∀ (o : Option Nat) (e : Nat) (nodes : View) (id : tree.NodeId) (i : Usize), i.val = e + 1 →
      Means nodes id (.matchClass cn pn (Spec.keywordNames kn) vn
        (Spec.extra (specToks toks) pos.val (e + 1))) →
      Q nodes (.seq (acc ++ [.opt (o.map Spec.PTree.tok)] ++ [.tok e])) ⟨id, i⟩) :
    closeS s1 pos cls a arguments ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n [.opt (.tok .Comma), .tok .Rpar] acc a.val) f Q s1 r s' ⦄ := by
  unfold closeS
  refine optS_at st toks src seeds pos f Q .Comma disc_comma s1 hg a a.val rfl _ _ _ ?_ ?_
  · intro e he' hkc
    refine tokS_at st toks src seeds pos f Q .Rpar disc_rpar (by simp) he s1 hg hm hms e _ he' _ _ _ ?_
    intro hkR hlt2
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rpar hkR (by simp [Spec.isLayoutKind])
    step as ⟨i2, hi2⟩
    refine final_post st toks src seeds pos f Q s1 s1 _ e _ _
      (.matchClass cn pn (Spec.keywordNames kn) vn (Spec.extra (specToks toks) pos.val (e.val + 1)))
      rfl (Grow.refl _) hm hms (by scalar_tac) hel hkind ?_ ?_
    · intro nodes id i' hi2' hmeans
      exact hQ (some a.val) e.val nodes id i' hi2' hmeans
    · refine WP.spec_mono (classnode_extra toks hr s1 pos e i2 hi2 cls arguments hg (by scalar_tac) hel hkind
        cn pn vn kn hc hmp hmk hmv hn) ?_
      rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4⟩
      exact ⟨a1, a2, a3, a4⟩
  · intro e he' hkc
    refine tokS_at st toks src seeds pos f Q .Rpar disc_rpar (by simp) he s1 hg hm hms e _ he' _ _ _ ?_
    intro hkR hlt2
    obtain ⟨hel, hkind⟩ := nonlayout_at toks e.val .Rpar hkR (by simp [Spec.isLayoutKind])
    step as ⟨i2, hi2⟩
    refine final_post st toks src seeds pos f Q s1 s1 _ e _ _
      (.matchClass cn pn (Spec.keywordNames kn) vn (Spec.extra (specToks toks) pos.val (e.val + 1)))
      rfl (Grow.refl _) hm hms (by scalar_tac) hel hkind ?_ ?_
    · intro nodes id i' hi2' hmeans
      exact hQ none e.val nodes id i' hi2' hmeans
    · refine WP.spec_mono (classnode_extra toks hr s1 pos e i2 hi2 cls arguments hg (by scalar_tac) hel hkind
        cn pn vn kn hc hmp hmk hmv hn) ?_
      rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4⟩
      exact ⟨a1, a2, a3, a4⟩

end seedbed_python.parser
