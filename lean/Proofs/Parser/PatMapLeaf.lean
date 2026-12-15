import Proofs.Parser.PatMappingNode
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tokS_at (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hne : k ≠ .EndOfFile) (he : EndsEof toks) (s : Parser) (hg : Good toks s)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (q : Usize) (p : Nat) (hp : q.val = p)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (K : Result AltOut)
    (hK : Spec.kindAt (specToks toks) q.val = some k → q.val + 1 < toks.val.length →
      K ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.tok q.val]) (q.val + 1)) f Q s r s' ⦄) :
    tokS s q k K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.tok k :: rest) acc p) f Q s r s' ⦄ := by
  subst hp
  exact tokS_spec st toks src seeds pos f Q k hk hne he s hg hm hms q rest acc K hK

theorem optS_at (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (s : Parser) (hg : Good toks s) (q : Usize) (p : Nat) (hp : q.val = p)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (K : Usize → Result AltOut)
    (hy : ∀ e : Usize, e.val = p + 1 → Spec.kindAt (specToks toks) p = some k →
      K e ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.opt (some (.tok p))]) (p + 1))
        f Q s r s' ⦄)
    (hn : ∀ e : Usize, e.val = p → Spec.kindAt (specToks toks) p ≠ some k →
      K e ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.opt none]) p) f Q s r s' ⦄) :
    optS s q k K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.tok k) :: rest) acc p) f Q s r s' ⦄ := by
  subst hp
  exact optS_spec st toks src seeds pos f Q k hk s hg q rest acc K hy hn

theorem callS_at {T : Type} (Mv : T → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT T) (s : Parser) (i x : Usize) (p : Nat) (hp : i.val = p)
    (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit T → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → p ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callS fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc p) f Q s r s' ⦄ := by
  subst hp
  exact callS_spec Mv st toks src seeds pos f Q N fN s i x hf hC rest acc K
    (fun s1 hit v a1 a2 a3 a4 a5 a6 a7 _ => hK s1 hit v a1 a2 a3 a4 a5 a6 a7)

theorem final_postT (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (s s1 : Parser) (m : Result AltOut) (e : Usize) (F : Nat → Option (Spec.Res Spec.Value))
    (T : Spec.PTree Spec.Value) (v : Spec.Node)
    (hF : ∀ n, F n = some (.ok T (e.val + 1)))
    (hgr : Grow s s1)
    (hm1 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms1 : MemoSolid toks s1.memo.val) (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length)
    (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false)
    (hQ : ∀ nodes id i, i.val = e.val + 1 → Means nodes id v → Q nodes T ⟨id, i⟩)
    (hm : m ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧ Means (viewOf s') id v) ⦄) :
    m ⦃ r s' => AltPost st toks src seeds pos F f Q s r s' ⦄ := by
  refine WP.spec_mono hm ?_
  rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4⟩
  rcases a4 with ⟨rfl, hbig⟩ | ⟨id, i, rfl, hi, hid, hmean⟩
  · exact ⟨a1, hgr.trans a2, trivial, trivial, trivial, hbig⟩
  · have hp1 : i.val - 1 = e.val := by scalar_tac
    refine ⟨a1, hgr.trans a2, ⟨by scalar_tac, by scalar_tac, hid⟩,
      ⟨by scalar_tac, by scalar_tac, by simp only [hp1]; exact hkind⟩,
      ⟨by rw [a3]; exact MemoCorrect.grow hm1 a2.2, by rw [a3]; exact hms1⟩,
      T, eventually_const (fun n => by rw [hF n, hi]), hQ _ _ _ hi hmean⟩

theorem final_post (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (s s1 : Parser) (m : Result AltOut) (e : Usize) (F : Nat → Option (Spec.Res Spec.Value))
    (acc : List (Spec.PTree Spec.Value)) (v : Spec.Node)
    (hF : F = fun n => SQ st (specSrc src) (specToks toks) n [] acc (e.val + 1))
    (hgr : Grow s s1)
    (hm1 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms1 : MemoSolid toks s1.memo.val) (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length)
    (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false)
    (hQ : ∀ nodes id i, i.val = e.val + 1 → Means nodes id v → Q nodes (.seq acc) ⟨id, i⟩)
    (hm : m ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧ Means (viewOf s') id v) ⦄) :
    m ⦃ r s' => AltPost st toks src seeds pos F f Q s r s' ⦄ :=
  final_postT st toks src seeds pos f Q s s1 m e F (.seq acc) v (fun n => by rw [hF]; rfl) hgr hm1 hms1 hpe
    hel hkind hQ hm

theorem empty_pairs_eq : pattern.empty_pairs ⦃ p =>
    p = (alloc.vec.Vec.new (Option tree.NodeId), alloc.vec.Vec.new tree.NodeId) ⦄ := by
  unfold pattern.empty_pairs
  simp only [WP.spec_ok]

theorem meansO_nil (l : View) : MeansOAll l [] [] := ⟨0, fun _ _ => rfl⟩

theorem mapnode_extra (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (pos e i2 : Usize) (hi2 : i2.val = e.val + 1)
    (items : alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId)
    (rest : Option text.TextRange) (hg : Good toks s1) (hpe : pos.val ≤ e.val)
    (hel : e.val < toks.val.length) (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false)
    (kn : List (Option Spec.Node)) (vn : List Spec.Node)
    (hmk : MeansOAll (viewOf s1) items.1.val kn) (hmv : MeansAll (viewOf s1) items.2.val vn) :
    pattern.mapping_node s1 pos i2 items rest ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchMapping (Spec.presentNodes kn) vn (rest.map specSpan)
          (Spec.extra (specToks toks) pos.val (e.val + 1)))) ⦄ := by
  step with mapping_node_spec toks hr s1 pos i2 items rest hg (by scalar_tac) (by scalar_tac) kn vn hmk hmv
    as ⟨r, s', b1, b2, b3, b4⟩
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

def leafA (s1 : Parser) (pos : Usize) (rest : Hit tree.NodeId) (e : Usize) : Result AltOut := do
  let i1 ← rest.«end» - 1#usize
  let nm ← action.node_range s1 i1 rest.«end»
  let i2 ← e + 1#usize
  let p ← pattern.empty_pairs
  pattern.mapping_node s1 pos i2 p (some nm)

def leafB (s1 : Parser) (pos : Usize) (items : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId))
    (rest : Hit tree.NodeId) (e : Usize) : Result AltOut := do
  let i2 ← rest.«end» - 1#usize
  let nm ← action.node_range s1 i2 rest.«end»
  let i3 ← e + 1#usize
  pattern.mapping_node s1 pos i3 items.value (some nm)

def leafC (s1 : Parser) (pos : Usize) (items : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId))
    (e : Usize) : Result AltOut := do
  let i1 ← e + 1#usize
  pattern.mapping_node s1 pos i1 items.value none

theorem rest_name (toks : alloc.vec.Vec token.Token) (s1 : Parser) (hg : Good toks s1) (rest : Hit tree.NodeId)
    (hge : 1 ≤ rest.«end».val) (hre : rest.«end».val ≤ toks.val.length) :
    ∀ i1 : Usize, i1.val = rest.«end».val - 1 →
    action.node_range s1 i1 rest.«end» ⦃ nm =>
      Option.map specSpan (some nm) = some (Spec.tokSpan (specToks toks) i1.val) ⦄ := by
  intro i1 hi1
  have ht := hg.1
  have hpl : i1.val < s1.tokens.val.length := by rw [ht]; scalar_tac
  have hpt : i1.val < toks.val.length := by scalar_tac
  step with node_range_exact s1 i1 rest.«end» hpl (by scalar_tac) as ⟨nm, hnm⟩
  have hrng : (⟨(s1.tokens.val[i1.val]'hpl).range.start, (s1.tokens.val[i1.val]'hpl).range.«end»⟩ :
      text.TextRange) = (toks.val[i1.val]'hpt).range := by
    simp only [ht]
  rw [hnm, hrng]
  simp only [Option.map_some]
  rw [tokSpan_spec toks i1.val hpt]

theorem kind_ex (toks : alloc.vec.Vec token.Token) (p : Nat) (k : token.TokenKind)
    (h : Spec.kindAt (specToks toks) p = some k) :
    ∃ hl : p < toks.val.length, (toks.val[p]).kind = k := by
  rw [kindAt_specToks] at h
  cases hq : toks.val[p]? with
  | none => simp [hq] at h
  | some t =>
    simp only [hq, Option.map_some, Option.some.injEq] at h
    obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp hq
    exact ⟨hl, by rw [hget]; exact h⟩

theorem nonlayout_at (toks : alloc.vec.Vec token.Token) (p : Nat) (k : token.TokenKind)
    (h : Spec.kindAt (specToks toks) p = some k) (hl : Spec.isLayoutKind k = false) :
    ∃ hel : p < toks.val.length, Spec.isLayoutKind (toks.val[p]).kind = false := by
  obtain ⟨hel, hk⟩ := kind_ex toks p k h
  exact ⟨hel, by rw [hk]; exact hl⟩

theorem leafA_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser) (hg : Good toks s1)
    (pos : Usize) (rest : Hit tree.NodeId) (e : Usize) (hge : 1 ≤ rest.«end».val)
    (hre : rest.«end».val ≤ toks.val.length) (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length)
    (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false) :
    leafA s1 pos rest e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchMapping [] [] (some (Spec.tokSpan (specToks toks) (rest.«end».val - 1)))
          (Spec.extra (specToks toks) pos.val (e.val + 1)))) ⦄ := by
  unfold leafA
  step as ⟨i1, hi1⟩
  step with rest_name toks s1 hg rest hge hre i1 hi1 as ⟨nm, hnm⟩
  step as ⟨i2, hi2⟩
  step with empty_pairs_eq as ⟨p, hp⟩
  subst hp
  step with mapnode_extra toks hr s1 pos e i2 hi2 (alloc.vec.Vec.new (Option tree.NodeId), alloc.vec.Vec.new tree.NodeId) (some nm) hg hpe hel hkind [] [] (meansO_nil _)
    (MeansAll.nil _) as ⟨r, s', b1, b2, b3, b4⟩
  refine ⟨b1, b2, b3, ?_⟩
  rcases b4 with hb | ⟨id, i, hr', hi, hid, hm⟩
  · exact Or.inl hb
  · refine Or.inr ⟨id, i, hr', hi, hid, ?_⟩
    rw [hnm, hi1] at hm
    simpa [Spec.presentNodes] using hm

theorem leafB_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser) (hg : Good toks s1)
    (pos : Usize) (items : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId))
    (rest : Hit tree.NodeId) (e : Usize) (hge : 1 ≤ rest.«end».val)
    (hre : rest.«end».val ≤ toks.val.length) (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length)
    (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false)
    (kn : List (Option Spec.Node)) (vn : List Spec.Node)
    (hmk : MeansOAll (viewOf s1) items.value.1.val kn) (hmv : MeansAll (viewOf s1) items.value.2.val vn) :
    leafB s1 pos items rest e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchMapping (Spec.presentNodes kn) vn
          (some (Spec.tokSpan (specToks toks) (rest.«end».val - 1)))
          (Spec.extra (specToks toks) pos.val (e.val + 1)))) ⦄ := by
  unfold leafB
  step as ⟨i1, hi1⟩
  step with rest_name toks s1 hg rest hge hre i1 hi1 as ⟨nm, hnm⟩
  step as ⟨i2, hi2⟩
  step with mapnode_extra toks hr s1 pos e i2 hi2 _ (some nm) hg hpe hel hkind kn vn hmk hmv
    as ⟨r, s', b1, b2, b3, b4⟩
  refine ⟨b1, b2, b3, ?_⟩
  rcases b4 with hb | ⟨id, i, hr', hi, hid, hm⟩
  · exact Or.inl hb
  · refine Or.inr ⟨id, i, hr', hi, hid, ?_⟩
    rw [hnm, hi1] at hm
    exact hm

theorem leafC_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser) (hg : Good toks s1)
    (pos : Usize) (items : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId))
    (e : Usize) (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length)
    (hkind : Spec.isLayoutKind (toks.val[e.val]'hel).kind = false)
    (kn : List (Option Spec.Node)) (vn : List Spec.Node)
    (hmk : MeansOAll (viewOf s1) items.value.1.val kn) (hmv : MeansAll (viewOf s1) items.value.2.val vn) :
    leafC s1 pos items e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = e.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchMapping (Spec.presentNodes kn) vn none
          (Spec.extra (specToks toks) pos.val (e.val + 1)))) ⦄ := by
  unfold leafC
  step as ⟨i1, hi1⟩
  step with mapnode_extra toks hr s1 pos e i1 hi1 _ none hg hpe hel hkind kn vn hmk hmv
    as ⟨r, s', b1, b2, b3, b4⟩
  exact ⟨b1, b2, b3, b4⟩

end seedbed_python.parser
