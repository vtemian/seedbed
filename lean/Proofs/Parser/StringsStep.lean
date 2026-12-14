import Proofs.Parser.StringsLoopStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_tstring_none (src : Slice U8) (s : Parser) (pos b : Usize) :
    string.parse_tstring src s pos b = ok (.Ok none, s) := by
  unfold string.parse_tstring not_yet no_match
  simp

def stringsAlt0 : Spec.Peg Spec.Rule := .seq [.plus (.choice [.ref .fstring, .ref .string])]

def stringsAlt1 : Spec.Peg Spec.Rule := .seq [.plus (.ref .tstring)]

theorem strings_body (st : Spec.Stubs) : (Spec.grammar st).body .strings =
    .choice ([stringsAlt0] ++ [stringsAlt1]) := rfl

theorem strings_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .strings = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

def StringsF (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => (cx st (specSrc src) (specToks toks) p n stringsAlt0).bind
    (chooseNext 0 ((cx st (specSrc src) (specToks toks) p n stringsAlt1).bind (chooseNext 1 (some .fail))))

theorem strings_chain (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p n : Nat) :
    Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (n + 1) [] p .strings =
      (StringsF st src toks p n).map (Spec.ruleRes (Spec.grammar st) (specSrc src) (specToks toks) .strings p) := by
  rw [chain_run st _ _ .strings p [stringsAlt0] stringsAlt1 (strings_not_leftRec st) (strings_body st) n]
  rfl

theorem strings_actions (st : Spec.Stubs) (toks : List Spec.Tok) (src : List Nat) (p q : Nat) (items : List (Spec.PTree Spec.Value)) :
    (Spec.grammar st).action src toks .strings p q (.alt 0 (.seq [.list items])) =
      .node (Spec.concatenateStrings src (Spec.extra toks p q) (Spec.altNodes items)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.stringsAction]

theorem strings_fit {seeds : Seeds} {pos : Nat} (R : Spec.Rule) (hfit : SeedsFit .strings seeds pos)
    (hR : rank R < rank .strings) : ∀ p, pos ≤ p → SeedsFit R seeds p := by
  intro p hp
  rcases Nat.eq_or_lt_of_le hp with h | h
  · subst h
    exact hfit.lower hR
  · exact hfit.later h

theorem strings_alt0_cx (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p n : Nat) :
    cx st (specSrc src) (specToks toks) p n stringsAlt0 =
      SQ st (specSrc src) (specToks toks) n [.plus (.choice [.ref .fstring, .ref .string])] [] p := rfl

theorem strings_alt1_cx (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p n : Nat) :
    cx st (specSrc src) (specToks toks) p n stringsAlt1 =
      SQ st (specSrc src) (specToks toks) n [.plus (.ref .tstring)] [] p := rfl

theorem strings_raw_alt (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (x pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .strings seeds pos.val) (hp : pos.val < toks.val.length)
    (hF : RuleSpec st toks src .fstring string.parse_fstring x)
    (hS : RuleSpec st toks src .string string.parse_string x)
    (hT : RuleSpec st toks src .tstring string.parse_tstring x) :
    AltSpec st toks src seeds pos string.strings_raw x (StringsF st src toks pos.val) ((x.val + 1) / 2 - 1)
      (ActQ st (specSrc src) (specToks toks) .strings pos.val) := by
  intro s hg hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  unfold string.strings_raw string.repeat_string_part
  step with repeat_string_part_loop_step st toks src seeds hr he x ((x.val + 1) / 2 - 1) pos
    (fun p hpp hpl => string_part_alt st toks src seeds p x _
      (strings_fit .fstring hfit (by simp [rank]) p hpp) (strings_fit .string hfit (by simp [rank]) p hpp)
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
        have h1 := plusC_error st src toks [] pos.val g3
        refine agree_first (Fa := fun n => cx st (specSrc src) (specToks toks) pos.val n stringsAlt0) ?_ (by simp)
        exact h1
      | TooDeep o =>
        have h1 := plusC_none st src toks [] pos.val _ g3
        show (cx st (specSrc src) (specToks toks) pos.val _ stringsAlt0).bind _ = none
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
        · have h1 : Eventually (fun n => SQ st (specSrc src) (specToks toks) n
              [.plus (.choice [.ref .fstring, .ref .string])] [] pos.val)
              (.ok (.seq ([] ++ [.list (a :: rest)])) val.«end».val) :=
            plusC_ok st src toks [] pos.val val.«end».val a rest (by
              have := c10
              rw [hac] at this
              simpa using this)
          refine agree_first (Fa := fun n => cx st (specSrc src) (specToks toks) pos.val n stringsAlt0)
            ?_ (by simp)
          refine ⟨.seq [.list (a :: rest)], ?_, ?_⟩
          · rw [he2]; exact h1
          · refine ⟨_, strings_actions st _ _ pos.val _ _, ?_⟩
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
      have hev := plusC_fail st src toks [] pos.val pos.val (by
        have := c10
        rw [hend] at this
        simpa using this)
      have hts : string.template_strings src s1 pos x = ok (.Ok none, s1) := by
        unfold string.template_strings
        rw [parse_tstring_none]
        simp [core.result.Result.Insts.CoreOpsTry.branch, no_match]
      rw [hts]
      simp only [WP.spec_ok]
      have hT1 := hT seeds s1 pos he (hfit.lower (by simp [rank])) g1 hp (by have := g2.1; scalar_tac) c4 c5
      rw [parse_tstring_none] at hT1
      simp only [WP.spec_ok] at hT1
      obtain ⟨-, -, -, -, -, hag, -⟩ := hT1
      have hev1 : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n stringsAlt1)
          Spec.Res.fail := by
        have := plusN_fail st src toks .tstring [] pos.val pos.val
          (iterAns_fail (StepN st src toks .tstring) (ev_run hag))
        exact this
      refine ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
      refine agree_next (Fa := fun n => cx st (specSrc src) (specToks toks) pos.val n stringsAlt0) ?_ hev ?_
      · exact cx_mono st (specSrc src) (specToks toks) pos.val stringsAlt0
      · exact eventually_bind hev1 (eventually_const (fun _ => rfl))

theorem strings_raw_step (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hF : RuleSpec st toks src .fstring string.parse_fstring x)
    (hS : RuleSpec st toks src .string string.parse_string x)
    (hT : RuleSpec st toks src .tstring string.parse_tstring x) :
    RawSpec st toks src (specRule .Strings) string.strings_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  exact raw_of_alt st toks src seeds .strings _ x pos s (StringsF st src toks pos.val)
    (strings_chain st src toks pos.val) hg hml hm hms
    (strings_raw_alt h32 st toks src seeds hr x pos he hfit hp hF hS hT)

theorem parse_strings_eq : string.parse_strings = viaDescend (memoBody .Strings) := by
  funext src s pos x
  unfold string.parse_strings viaDescend memoBody
  rfl

theorem strings_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Strings = string.strings_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem parse_strings_step (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .fstring string.parse_fstring c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .string string.parse_string c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .tstring string.parse_tstring c) :
    RuleSpec st toks src .strings string.parse_strings b := by
  rw [parse_strings_eq]
  exact memo_rule_step st toks src .Strings string.strings_raw strings_dispatch_eq b
    (fun c hc => strings_raw_step h32 st toks src hr c (hF c hc) (hS c hc) (hT c hc))

end seedbed_python.parser
