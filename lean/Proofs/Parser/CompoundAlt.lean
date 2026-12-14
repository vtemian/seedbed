import Proofs.Parser.AltChain
import Proofs.Parser.StmtBase
import Proofs.Parser.SimpleStmtAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem AltSpecS.mono (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    {Q Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hq : ∀ nodes t hit, Q nodes t hit → Q' nodes t hit)
    (h : AltSpecS st toks src seeds pos g x F f Q) : AltSpecS st toks src seeds pos g x F f Q' := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨a1, a2, a3, a4, a5, ?_⟩
  match r, a6 with
  | .Ok none, h => exact h
  | .Ok (some hit), ⟨t, e, hq0⟩ => exact ⟨t, e, hq _ _ _ hq0⟩
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact h
  | .Err .TooLarge, h => exact h

theorem AltSpecS.tail (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (k : Spec.PTree Spec.Value → Spec.PTree Spec.Value)
    {Q Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hq : ∀ nodes t hit, Q nodes t hit → Q' nodes (k t) hit)
    (h : AltSpecS st toks src seeds pos g x F f Q) :
    AltSpecS st toks src seeds pos g x (fun n => (F n).bind (tailRes k)) f Q' := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, agree_tail a6 (fun t hit h => hq _ _ _ h)⟩

theorem ref_altS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hT : StmtSpec st toks src N fN y) :
    AltSpecS st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (.ref N)) f
      (fun nodes t hit => ∃ v, t = .val (.node v) ∧ Means nodes hit.value v) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ c6)
    (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩)
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

theorem pass_altS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (pos y : Usize) (f : Nat)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : StmtSpec st toks src N fN y) :
    AltSpecS st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ActQ st (specSrc src) (specToks toks) R pos.val (viewOf s1) (.alt i t) hit)
    (agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ c6)
      (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact hact _ v, hmv⟩)
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n N)
  rw [← hF] at hA
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

theorem orElse_specS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f0 fr : RuleFn) (F0 Fr : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (hm : Mono F0)
    (h0 : AltSpecS st toks src seeds pos f0 x F0 f (fun nodes t hit => Q nodes (.alt i t) hit))
    (hr : AltSpecS st toks src seeds pos fr x Fr f Q) :
    AltSpecS st toks src seeds pos (orElse f0 fr) x (fun n => (F0 n).bind (chooseNext i (Fr n))) f Q := by
  intro s hg hml hm' hms
  unfold orElse
  step with h0 s hg hml hm' hms as ⟨r1, s1, h1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨a1, a2, trivial, trivial, trivial, agree_first a6 (by simp [resErr])⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | some hit =>
      simp only [WP.spec_ok]
      exact ⟨a1, a2, a3, a4, a5, agree_first a6 (by simp)⟩
    | none =>
      simp only []
      step with hr s1 a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
      exact ⟨b1, a2.trans b2, b3, b4, b5, agree_next hm a6 b6⟩

def AltsOkS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) :
    List (RuleFn × Spec.Peg Spec.Rule) → Nat → Prop
  | [], _ => True
  | a :: rest, i =>
    AltSpecS st toks src seeds pos a.1 x (fun n => cx st (specSrc src) (specToks toks) pos.val n a.2) f
      (fun nodes t hit => Q nodes (.alt i t) hit) ∧ AltsOkS st toks src seeds pos x f Q rest (i + 1)

theorem altChain_specS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (last : RuleFn × Spec.Peg Spec.Rule) :
    ∀ (l : List (RuleFn × Spec.Peg Spec.Rule)) (i : Nat), AltsOkS st toks src seeds pos x f Q l i →
      AltSpecS st toks src seeds pos last.1 x (fun n => cx st (specSrc src) (specToks toks) pos.val n last.2) f
        (fun nodes t hit => Q nodes (.alt (i + l.length) t) hit) →
      AltSpecS st toks src seeds pos (altChain l last) x
        (fun n => chainTo (l.map (fun a => cx st (specSrc src) (specToks toks) pos.val n a.2)) i
          (cx st (specSrc src) (specToks toks) pos.val n last.2)) f Q := by
  intro l
  induction l with
  | nil =>
    intro i _ hlast
    exact last_specS st toks src seeds pos x last.1 _ f i Q hlast
  | cons a rest ih =>
    intro i hl hlast
    obtain ⟨h0, h1⟩ := hl
    exact orElse_specS st toks src seeds pos x a.1 (altChain rest last) _ _ f i Q
      (cx_mono st (specSrc src) (specToks toks) pos.val a.2) h0
      (ih (i + 1) h1 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hlast))

theorem guard_pred_altS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (G : Slice U8 → Parser → Usize → Result Bool) (e X : Spec.Peg Spec.Rule) (g : RuleFn) (f : Nat)
    {Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hG : ∀ s, Good toks s → G src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some .fail) ⦄)
    (hX : AltSpecS st toks src seeds pos g x (fun n => cx st (specSrc src) (specToks toks) pos.val n X) f Q') :
    AltSpecS st toks src seeds pos (guardPFn G g) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead e, X])) f
      (fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧ Q' nodes t' hit) := by
  intro s hg hml hm hms
  unfold guardPFn
  step with hG s hg as ⟨bb, hbb⟩
  split
  · rename_i hb
    have hP : ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some (.ok .empty pos.val) := by
      rcases hbb with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · simp [h] at hb
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead e, X])) =
        fun n => (cx st (specSrc src) (specToks toks) pos.val n X).bind
          (tailRes (fun t => .seq [.empty, t])) :=
      funext (fun n => ahead_true st _ _ _ _ pos.val n (hP n))
    rw [hF]
    exact (AltSpecS.tail st toks src seeds pos g x _ f (fun t => .seq [.empty, t])
      (fun nodes t hit h => ⟨t, rfl, h⟩) hX) s hg hml hm hms
  · rename_i hb
    have hP : ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some .fail := by
      rcases hbb with ⟨h, _⟩ | ⟨_, h⟩
      · simp [h] at hb
      · exact h
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n =>
      ahead_false st _ _ _ _ pos.val n (hP n))⟩

theorem guarded_pred_altS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (G : Slice U8 → Parser → Usize → Result Bool)
    (e : Spec.Peg Spec.Rule) (pos y : Usize) (f : Nat)
    (hG : ∀ s, Good toks s → G src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some .fail) ⦄)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.empty, .val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : StmtSpec st toks src N fN y) :
    AltSpecS st toks src seeds pos (guardPFn G fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead e, .ref N])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) :=
  AltSpecS.mono st toks src seeds pos _ y _ f
    (fun nodes t hit ⟨t', htt, v, htv, hmv⟩ => ⟨v, by rw [htt, htv]; exact hact _ v, hmv⟩)
    (guard_pred_altS st toks src seeds pos y G e (.ref N) fN f hG
      (ref_altS st toks src seeds N fN pos y f hf hfit he hp hT))

def guard1 (k : token.TokenKind) : Slice U8 → Parser → Usize → Result Bool := fun _ s pos =>
  parser.«at» s pos k

def guard2 (k1 k2 : token.TokenKind) : Slice U8 → Parser → Usize → Result Bool := fun _ s pos => do
  let b ← parser.«at» s pos k1
  if b then ok true else parser.«at» s pos k2

def guard3 (k1 k2 k3 : token.TokenKind) : Slice U8 → Parser → Usize → Result Bool := fun _ s pos => do
  let b ← parser.«at» s pos k1
  if b then ok true else do
    let b1 ← parser.«at» s pos k2
    if b1 then ok true else parser.«at» s pos k3

theorem guard1_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (s : Parser) (hg : Good toks s) : guard1 k src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.tok k)) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.tok k)) = some .fail) ⦄ := by
  have ht := hg.1
  unfold guard1
  step with at_kind_spec s pos k hk as ⟨b1, hb1⟩
  by_cases h1 : b1 = true
  · left
    refine ⟨h1, fun n => ?_⟩
    obtain ⟨hlt, hkk⟩ := hb1.mp h1
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    simp [cx, Spec.exec, Spec.aheadRes, hk']
  · right
    have h1f : b1 = false := by simpa using h1
    refine ⟨h1f, fun n => ?_⟩
    have hk1 := kindAt_of_not_at toks s pos.val k ht (fun h => h1 (hb1.mpr h))
    simp [cx, Spec.exec, Spec.aheadRes, hk1]

theorem guard2_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (k1 k2 : token.TokenKind) (hk1 : ∀ k', k'.read_discriminant = k1.read_discriminant ↔ k' = k1)
    (hk2 : ∀ k', k'.read_discriminant = k2.read_discriminant ↔ k' = k2)
    (s : Parser) (hg : Good toks s) : guard2 k1 k2 src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.choice [.tok k1, .tok k2])) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.choice [.tok k1, .tok k2])) = some .fail) ⦄ := by
  have ht := hg.1
  unfold guard2
  step with at_kind_spec s pos k1 hk1 as ⟨b1, hb1⟩
  split
  · rename_i h1
    simp only [WP.spec_ok]
    left
    refine ⟨by simp, fun n => ?_⟩
    obtain ⟨hlt, hkk⟩ := hb1.mp h1
    have hk' := kindAt_of_at toks s pos.val k1 ht hlt hkk
    simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
  · rename_i h1
    have hkn1 := kindAt_of_not_at toks s pos.val k1 ht (fun h => h1 (hb1.mpr h))
    step with at_kind_spec s pos k2 hk2 as ⟨b2, hb2⟩
    by_cases h2 : b2 = true
    · left
      refine ⟨h2, fun n => ?_⟩
      obtain ⟨hlt, hkk⟩ := hb2.mp h2
      have hk' := kindAt_of_at toks s pos.val k2 ht hlt hkk
      have hne : k2 ≠ k1 := fun h => hkn1 (by rw [hk', h])
      simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk', hne]
    · right
      have h2f : b2 = false := by simpa using h2
      refine ⟨h2f, fun n => ?_⟩
      have hkn2 := kindAt_of_not_at toks s pos.val k2 ht (fun h => h2 (hb2.mpr h))
      simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hkn2, hkn1]

theorem guard3_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (k1 k2 k3 : token.TokenKind) (hk1 : ∀ k', k'.read_discriminant = k1.read_discriminant ↔ k' = k1)
    (hk2 : ∀ k', k'.read_discriminant = k2.read_discriminant ↔ k' = k2)
    (hk3 : ∀ k', k'.read_discriminant = k3.read_discriminant ↔ k' = k3)
    (s : Parser) (hg : Good toks s) : guard3 k1 k2 k3 src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.choice [.tok k1, .tok k2, .tok k3])) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n
        (.ahead (.choice [.tok k1, .tok k2, .tok k3])) = some .fail) ⦄ := by
  have ht := hg.1
  unfold guard3
  step with at_kind_spec s pos k1 hk1 as ⟨b1, hb1⟩
  split
  · rename_i h1
    simp only [WP.spec_ok]
    left
    refine ⟨by simp, fun n => ?_⟩
    obtain ⟨hlt, hkk⟩ := hb1.mp h1
    have hk' := kindAt_of_at toks s pos.val k1 ht hlt hkk
    simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk']
  · rename_i h1
    have hkn1 := kindAt_of_not_at toks s pos.val k1 ht (fun h => h1 (hb1.mpr h))
    step with at_kind_spec s pos k2 hk2 as ⟨b2, hb2⟩
    split
    · rename_i h2
      simp only [WP.spec_ok]
      left
      refine ⟨by simp, fun n => ?_⟩
      obtain ⟨hlt, hkk⟩ := hb2.mp h2
      have hk' := kindAt_of_at toks s pos.val k2 ht hlt hkk
      have hne : k2 ≠ k1 := fun h => hkn1 (by rw [hk', h])
      simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk', hne]
    · rename_i h2
      have hkn2 := kindAt_of_not_at toks s pos.val k2 ht (fun h => h2 (hb2.mpr h))
      step with at_kind_spec s pos k3 hk3 as ⟨b3, hb3⟩
      by_cases h3 : b3 = true
      · left
        refine ⟨h3, fun n => ?_⟩
        obtain ⟨hlt, hkk⟩ := hb3.mp h3
        have hk' := kindAt_of_at toks s pos.val k3 ht hlt hkk
        have hne1 : k3 ≠ k1 := fun h => hkn1 (by rw [hk', h])
        have hne2 : k3 ≠ k2 := fun h => hkn2 (by rw [hk', h])
        simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk', hne1, hne2]
      · right
        have h3f : b3 = false := by simpa using h3
        refine ⟨h3f, fun n => ?_⟩
        have hkn3 := kindAt_of_not_at toks s pos.val k3 ht (fun h => h3 (hb3.mpr h))
        simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hkn3, hkn2, hkn1]

theorem compound_function_def_eq : statement.compound_function_def =
    guardPFn (guard3 .KwDef .At .KwAsync) definition.parse_function_def := by
  funext src s pos x
  unfold statement.compound_function_def guardPFn guard3
  simp only [Std.bind_assoc]
  congr 1
  funext b
  split
  · simp
  · simp only [Std.bind_assoc]
    congr 1
    funext b1
    split
    · simp
    · rfl

theorem compound_class_def_eq : statement.compound_class_def =
    guardPFn (guard2 .KwClass .At) definition.parse_class_def := by
  funext src s pos x
  unfold statement.compound_class_def guardPFn guard2
  simp only [Std.bind_assoc]
  congr 1
  funext b
  split
  · simp
  · rfl

theorem compound_with_eq : statement.compound_with =
    guardPFn (guard2 .KwWith .KwAsync) compound.parse_with_stmt := by
  funext src s pos x
  unfold statement.compound_with guardPFn guard2
  simp only [Std.bind_assoc]
  congr 1
  funext b
  split
  · simp
  · rfl

theorem compound_for_eq : statement.compound_for =
    guardPFn (guard2 .KwFor .KwAsync) compound.parse_for_stmt := by
  funext src s pos x
  unfold statement.compound_for guardPFn guard2
  simp only [Std.bind_assoc]
  congr 1
  funext b
  split
  · simp
  · rfl

theorem compound_if_eq : statement.compound_if = guardPFn (guard1 .KwIf) compound.parse_if_stmt := by
  funext src s pos x
  unfold statement.compound_if guardPFn guard1
  rfl

theorem compound_try_eq : statement.compound_try = guardPFn (guard1 .KwTry) compound.parse_try_stmt := by
  funext src s pos x
  unfold statement.compound_try guardPFn guard1
  rfl

theorem compound_while_eq : statement.compound_while =
    guardPFn (guard1 .KwWhile) compound.parse_while_stmt := by
  funext src s pos x
  unfold statement.compound_while guardPFn guard1
  rfl

def compoundHead : List (RuleFn × Spec.Peg Spec.Rule) :=
  [ (guardPFn (guard3 .KwDef .At .KwAsync) definition.parse_function_def,
      .seq [.ahead (.choice [.tok .KwDef, .tok .At, .tok .KwAsync]), .ref .function_def])
  , (guardPFn (guard1 .KwIf) compound.parse_if_stmt, guardedPeg .KwIf .if_stmt)
  , (guardPFn (guard2 .KwClass .At) definition.parse_class_def,
      .seq [.ahead (.choice [.tok .KwClass, .tok .At]), .ref .class_def])
  , (guardPFn (guard2 .KwWith .KwAsync) compound.parse_with_stmt,
      .seq [.ahead (.choice [.tok .KwWith, .tok .KwAsync]), .ref .with_stmt])
  , (guardPFn (guard2 .KwFor .KwAsync) compound.parse_for_stmt,
      .seq [.ahead (.choice [.tok .KwFor, .tok .KwAsync]), .ref .for_stmt])
  , (guardPFn (guard1 .KwTry) compound.parse_try_stmt, guardedPeg .KwTry .try_stmt)
  , (guardPFn (guard1 .KwWhile) compound.parse_while_stmt, guardedPeg .KwWhile .while_stmt) ]

def compoundLast : RuleFn × Spec.Peg Spec.Rule := (pattern.parse_match_stmt, passAlt .match_stmt)

theorem parse_compound_stmt_eq : statement.parse_compound_stmt =
    viaDescend (altChain compoundHead compoundLast) := by
  funext src s pos x
  unfold statement.parse_compound_stmt viaDescend
  simp only [compound_function_def_eq, compound_if_eq, compound_class_def_eq, compound_with_eq,
    compound_for_eq, compound_try_eq, compound_while_eq]
  rfl

theorem compound_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .compound_stmt =
    .choice (compoundHead.map Prod.snd ++ [compoundLast.2]) := rfl

theorem compound_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .compound_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem compound_stmt_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ i v, (Spec.grammar st).action src toks .compound_stmt p q (.alt i (.seq [.val (.node v)])) = .node v) ∧
    (∀ i v, (Spec.grammar st).action src toks .compound_stmt p q
      (.alt i (.seq [.empty, .val (.node v)])) = .node v) := by
  constructor <;> intro i v <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.compoundStmtAction,
    Spec.passOn]

theorem compound_stmt_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hF : StmtSpec st toks src .function_def definition.parse_function_def x)
    (hI : StmtSpec st toks src .if_stmt compound.parse_if_stmt x)
    (hC : StmtSpec st toks src .class_def definition.parse_class_def x)
    (hW : StmtSpec st toks src .with_stmt compound.parse_with_stmt x)
    (hR : StmtSpec st toks src .for_stmt compound.parse_for_stmt x)
    (hT : StmtSpec st toks src .try_stmt compound.parse_try_stmt x)
    (hL : StmtSpec st toks src .while_stmt compound.parse_while_stmt x)
    (hM : StmtSpec st toks src .match_stmt pattern.parse_match_stmt x) :
    RawSpecS st toks src .compound_stmt (altChain compoundHead compoundLast) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : ((x.val + 1) / 2 - 1) ≤ x.val / 2 := by scalar_tac
  have hl : ∀ N, rank N < rank .compound_stmt → SeedsFit N seeds pos.val :=
    fun N hN => SeedsFit.lower hfit hN
  have ha := compound_stmt_actions (src := specSrc src) st (specToks toks) pos.val
  refine raw_of_altS st toks src seeds .compound_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (altChain_specS st toks src seeds pos x _ (ActQ st (specSrc src) (specToks toks) .compound_stmt pos.val)
      compoundLast compoundHead 0 ?_ ?_)
  · rw [chain_run st _ _ .compound_stmt pos.val (compoundHead.map Prod.snd) compoundLast.2
      (compound_stmt_not_leftRec st) (compound_stmt_body st) n]
    rfl
  · refine ⟨guarded_pred_altS st toks src seeds .compound_stmt .function_def 0 _ _
      (.choice [.tok .KwDef, .tok .At, .tok .KwAsync]) pos x _
      (fun s' hg' => guard3_spec st toks src pos _ _ _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 0 v) (hl .function_def (by decide)) he hp hf hF, ?_⟩
    refine ⟨guarded_pred_altS st toks src seeds .compound_stmt .if_stmt 1 _ _ (.tok .KwIf) pos x _
      (fun s' hg' => guard1_spec st toks src pos _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 1 v) (hl .if_stmt (by decide)) he hp hf hI, ?_⟩
    refine ⟨guarded_pred_altS st toks src seeds .compound_stmt .class_def 2 _ _
      (.choice [.tok .KwClass, .tok .At]) pos x _
      (fun s' hg' => guard2_spec st toks src pos _ _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 2 v) (hl .class_def (by decide)) he hp hf hC, ?_⟩
    refine ⟨guarded_pred_altS st toks src seeds .compound_stmt .with_stmt 3 _ _
      (.choice [.tok .KwWith, .tok .KwAsync]) pos x _
      (fun s' hg' => guard2_spec st toks src pos _ _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 3 v) (hl .with_stmt (by decide)) he hp hf hW, ?_⟩
    refine ⟨guarded_pred_altS st toks src seeds .compound_stmt .for_stmt 4 _ _
      (.choice [.tok .KwFor, .tok .KwAsync]) pos x _
      (fun s' hg' => guard2_spec st toks src pos _ _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 4 v) (hl .for_stmt (by decide)) he hp hf hR, ?_⟩
    refine ⟨guarded_pred_altS st toks src seeds .compound_stmt .try_stmt 5 _ _ (.tok .KwTry) pos x _
      (fun s' hg' => guard1_spec st toks src pos _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 5 v) (hl .try_stmt (by decide)) he hp hf hT, ?_⟩
    exact ⟨guarded_pred_altS st toks src seeds .compound_stmt .while_stmt 6 _ _ (.tok .KwWhile) pos x _
      (fun s' hg' => guard1_spec st toks src pos _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) s' hg')
      (fun q v => (ha q).2 6 v) (hl .while_stmt (by decide)) he hp hf hL, trivial⟩
  · exact pass_altS st toks src seeds .compound_stmt .match_stmt 7 _ pos x _ (fun q v => (ha q).1 7 v)
      (hl .match_stmt (by decide)) he hp hf hM

theorem parse_compound_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hF : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .function_def definition.parse_function_def c)
    (hI : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .if_stmt compound.parse_if_stmt c)
    (hC : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .class_def definition.parse_class_def c)
    (hW : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .with_stmt compound.parse_with_stmt c)
    (hR : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .for_stmt compound.parse_for_stmt c)
    (hT : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .try_stmt compound.parse_try_stmt c)
    (hL : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .while_stmt compound.parse_while_stmt c)
    (hM : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .match_stmt pattern.parse_match_stmt c) :
    StmtSpec st toks src .compound_stmt statement.parse_compound_stmt b := by
  rw [parse_compound_stmt_eq]
  exact desc_stmt_step st toks src .compound_stmt _ b
    (fun c hc => compound_stmt_raw_step st toks src c (hF c hc) (hI c hc) (hC c hc) (hW c hc) (hR c hc)
      (hT c hc) (hL c hc) (hM c hc))

end seedbed_python.parser
