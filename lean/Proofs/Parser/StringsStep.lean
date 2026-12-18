import Proofs.Parser.CachedArgument
import Proofs.Parser.SingleString
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem strings_body : Spec.pythonGrammar.body .strings =
    .choice ([stringsAlt0] ++ [stringsAlt1]) := rfl

theorem strings_not_leftRec : Spec.pythonGrammar.leftRec .strings = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

def StringsF (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => (cx (specSrc src) (specToks toks) p n stringsAlt0).bind
    (chooseNext 0 ((cx (specSrc src) (specToks toks) p n stringsAlt1).bind (chooseNext 1 (some .fail))))

theorem strings_chain (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p n : Nat) :
    Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) (n + 1) [] p .strings =
      (StringsF src toks p n).map (Spec.ruleRes Spec.pythonGrammar (specSrc src) (specToks toks) .strings p) := by
  rw [chain_run _ _ .strings p [stringsAlt0] stringsAlt1 (strings_not_leftRec) (strings_body) n]
  rfl

theorem strings_full_alt (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (x pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .strings seeds pos.val) (hp : pos.val < toks.val.length)
    (hF : RuleSpec toks src .fstring string.parse_fstring x)
    (hS : RuleSpec toks src .string string.parse_string x)
    (hT : RuleSpec toks src .tstring string.parse_tstring x) :
    AltSpec toks src seeds pos string.strings_full x (StringsF src toks pos.val) ((x.val + 1) / 2 - 1)
      (ActQ (specSrc src) (specToks toks) .strings pos.val) := by
  intro s hg hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  unfold string.strings_full string.repeat_string_part
  step with repeat_string_part_loop_step toks src seeds hr he x ((x.val + 1) / 2 - 1) pos
    (fun p hpp hpl => string_part_alt toks src seeds p x _
      (strings_fit .fstring hfit (by decide) p hpp) (strings_fit .string hfit (by decide) p hpp)
      he hpl hf hF hS)
    (toks.val.length - pos.val + 1) s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ []
    (by simp only []; scalar_tac) (Nat.le_refl _) hp ⟨by simp [alloc.vec.Vec.new], Nat.le_of_lt hp⟩
    hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
      | InvalidSyntax o =>
        have h1 := plusC_error src toks [] pos.val g3
        refine agree_first (Fa := fun n => cx (specSrc src) (specToks toks) pos.val n stringsAlt0) ?_ (by simp)
        exact h1
      | TooDeep o =>
        have h1 := plusC_none src toks [] pos.val _ g3
        show (cx (specSrc src) (specToks toks) pos.val _ stringsAlt0).bind _ = none
        rw [strings_alt0_cx, h1]
        rfl
      | TooLarge => exact g3
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    dsimp only [unbranch]
    split
    · rename_i hgt
      have hgt' : pos.val < val.«end».val := by scalar_tac
      have hne : acc' ≠ [] := fun h => by have := c8 h; scalar_tac
      have hsol : SolidEnd toks val.«end».val := by
        rcases c3 with h | h
        · scalar_tac
        · exact h
      have hids : ids ≠ [] := by
        intro h
        subst h
        cases c7
        exact hne rfl
      have hitems : (alloc.vec.Vec.deref val.items).val ≠ [] := by
        simp only [alloc.vec.Vec.deref, c6]
        simpa [alloc.vec.Vec.new] using hids
      have hmeans : MeansAll (viewOf s1) (alloc.vec.Vec.deref val.items).val (Spec.altNodes acc') := by
        have : (alloc.vec.Vec.deref val.items).val = ids := by
          simp only [alloc.vec.Vec.deref, c6]
          simp [alloc.vec.Vec.new]
        rw [this]
        exact c7.meansAll
      step with concatenate_strings_content h32 toks src s1 _ pos val.«end» (Spec.altNodes acc') g1 hr hp
        c1.2 (fun _ => by obtain ⟨_, h, h'⟩ := hsol; exact ⟨h, h'⟩) hitems hmeans
        as ⟨r2, s2, d1, d2, d3, d4, d5⟩
      cases r2 with
      | Err e =>
        obtain ⟨e1, e2⟩ := d4 e rfl
        subst e1
        refine ⟨d1, g2.trans d2, trivial, trivial, trivial, ?_⟩
        exact e2
      | Ok o =>
        obtain ⟨h, rfl, he2, hmn⟩ := d5 o rfl
        have hsub := d2.2
        obtain ⟨a, rest, hac⟩ : ∃ a rest, acc' = a :: rest := by
          cases acc' with
          | nil => exact absurd rfl hne
          | cons a rest => exact ⟨a, rest, rfl⟩
        refine ⟨d1, g2.trans d2, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · rw [he2]; scalar_tac
        · rw [he2]; exact c1.2
        · exact hmn.lt
        · simp only [Solid, he2]; exact ⟨hsol.1, hsol.2⟩
        · rw [d3]; exact ⟨(c4.grow hsub), c5⟩
        · have h1 : Eventually (fun n => SQ (specSrc src) (specToks toks) n
              [.plus (.choice [.ref .fstring, .ref .string])] [] pos.val)
              (.ok (.seq ([] ++ [.list (a :: rest)])) val.«end».val) :=
            plusC_ok src toks [] pos.val val.«end».val a rest (by
              have := c10
              rw [hac] at this
              simpa using this)
          refine agree_first (Fa := fun n => cx (specSrc src) (specToks toks) pos.val n stringsAlt0)
            ?_ (by simp)
          refine ⟨.seq [.list (a :: rest)], ?_, ?_⟩
          · rw [he2]; exact h1
          · refine ⟨_, strings_actions _ _ pos.val _ _, ?_⟩
            rw [he2, ← hac]
            simpa using hmn
    · rename_i hle
      have hend : val.«end».val = pos.val := by
        have := c2
        scalar_tac
      have hnil : acc' = [] := by
        by_contra h
        have := c9 h
        scalar_tac
      subst hnil
      have hev := plusC_fail src toks [] pos.val pos.val (by
        have := c10
        rw [hend] at this
        simpa using this)
      refine WP.spec_mono (template_strings_alt h32 toks src seeds hr x pos he hfit hp hT s1 g1
        (by rw [g2.1]; exact hml) c4 c5) ?_
      rintro ⟨r2, s2⟩ ⟨b1, b2, b3, b4, b5, b6⟩
      refine ⟨b1, g2.trans b2, b3, b4, b5, ?_⟩
      refine agree_next (Fa := fun n => cx (specSrc src) (specToks toks) pos.val n stringsAlt0)
        (cx_mono (specSrc src) (specToks toks) pos.val stringsAlt0) hev ?_
      exact agree_last b6

theorem strings_raw_step (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hF : RuleSpec toks src .fstring string.parse_fstring x)
    (hS : RuleSpec toks src .string string.parse_string x)
    (hT : RuleSpec toks src .tstring string.parse_tstring x) :
    RawSpec toks src (specRule .Strings) string.strings_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold string.strings_raw
  step with SingleLiteral.guard toks s pos hg hr as ⟨single, hs⟩
  split
  · obtain ⟨hk, hnext, hf⟩ := hs (by assumption)
    refine WP.spec_mono (hS seeds s pos he (hfit.lower (by decide)) hg hp hml hm hms) ?_
    rintro ⟨r, s'⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, SingleLiteral.agrees (x := x) hk hnext hf h6, h7⟩
  · exact raw_of_alt toks src seeds .strings _ x pos s (StringsF src toks pos.val)
      (strings_chain src toks pos.val) hg hml hm hms
      (strings_full_alt h32 toks src seeds hr x pos he hfit hp hF hS hT)

def stringsBody : RuleFn := fun src s pos x => do
  if x > 32#usize then
    let single ← string.single_string s pos
    if single then string.parse_string src s pos x
    else memoBody .Strings src s pos x
  else memoBody .Strings src s pos x

theorem parse_strings_eq : string.parse_strings = viaDescend stringsBody := by
  funext src s pos x
  unfold string.parse_strings viaDescend stringsBody memoBody
  rfl

theorem strings_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Strings = string.strings_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem parse_strings_step (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec toks src .fstring string.parse_fstring c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .string string.parse_string c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec toks src .tstring string.parse_tstring c) :
    RuleSpec toks src .strings string.parse_strings b := by
  rw [parse_strings_eq]
  refine desc_rule_step toks src .strings stringsBody b ?_
  intro c hc
  have raw := strings_raw_step h32 toks src hr c (hF c hc) (hS c hc) (hT c hc)
  have memo := memoized_spec toks src .Strings string.strings_raw strings_dispatch_eq c raw
  intro seeds s pos he hfit hg hp hml hm hms
  have cached := memo seeds s pos he hfit hg hp hml hm hms
  unfold stringsBody
  split
  · obtain ⟨single, hs, _⟩ := result_witness (SingleLiteral.guard toks s pos hg hr)
    rw [hs, bind_ok]
    cases single
    · exact cached
    · have h := raw seeds s pos he hfit hg hp hml hm hms
      unfold string.strings_raw at h
      rw [hs, bind_ok] at h
      exact h
  · exact cached

end seedbed_python.parser
