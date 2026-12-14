import Proofs.Parser.StringsLoopStep
import Proofs.Parser.TstringConcat
import Proofs.Parser.TstringPlusLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def stringsAlt0 : Spec.Peg Spec.Rule := .seq [.plus (.choice [.ref .fstring, .ref .string])]

def stringsAlt1 : Spec.Peg Spec.Rule := .seq [.plus (.ref .tstring)]

theorem strings_actions (st : Spec.Stubs) (toks : List Spec.Tok) (src : List Nat) (p q : Nat) (items : List (Spec.PTree Spec.Value)) :
    (Spec.grammar st).action src toks .strings p q (.alt 0 (.seq [.list items])) =
      .node (Spec.concatenateStrings src (Spec.extra toks p q) (Spec.altNodes items)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.stringsAction]

theorem strings_actions1 (st : Spec.Stubs) (toks : List Spec.Tok) (src : List Nat) (p q : Nat) (items : List (Spec.PTree Spec.Value)) :
    (Spec.grammar st).action src toks .strings p q (.alt 1 (.seq [.list items])) =
      .node (Spec.concatenateTemplates (Spec.extra toks p q) (Spec.nodesOf items)) := by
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

theorem template_strings_alt (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (x pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .strings seeds pos.val) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .tstring string.parse_tstring x) :
    AltSpec st toks src seeds pos string.template_strings x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n stringsAlt1) ((x.val + 1) / 2 - 1)
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .strings pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  unfold string.template_strings string.repeat_tstring
  step with repeat_tstring_loop_step st toks src seeds hr he x ((x.val + 1) / 2 - 1) pos hf
    (fun e he' => strings_fit .tstring hfit (by simp [rank]) e he') hT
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
      | InvalidSyntax o => exact plusN_error st src toks .tstring [] pos.val g3
      | TooDeep o =>
        show (cx st (specSrc src) (specToks toks) pos.val _ stringsAlt1) = none
        rw [strings_alt1_cx]
        exact plusN_none st src toks .tstring [] pos.val _ g3
      | TooLarge => exact g3
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    dsimp only [unbranch]
    split
    · rename_i hend0
      have hend : val.«end».val = pos.val := by scalar_tac
      have hnil : acc' = [] := by
        by_contra h
        have := c9 h
        scalar_tac
      subst hnil
      have hev := plusN_fail st src toks .tstring [] pos.val pos.val (by
        have := c10
        rw [hend] at this
        simpa using this)
      simp only [no_match, bind_ok, WP.spec_ok]
      exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, hev⟩
    · rename_i hne
      have hgt' : pos.val < val.«end».val := by
        have h1 := c2
        have h2 : val.«end».val ≠ pos.val := fun h => hne (by scalar_tac)
        scalar_tac
      have hne : acc' ≠ [] := fun h => by have := c8 h; scalar_tac
      have hsol : SolidEnd toks val.«end».val := by
        rcases c3 with h | h
        · scalar_tac
        · exact h
      have hmeans : MeansAll (viewOf s1) (alloc.vec.Vec.deref val.items).val (Spec.nodesOf acc') := by
        have : (alloc.vec.Vec.deref val.items).val = ids := by
          simp only [alloc.vec.Vec.deref, c6]
          simp [alloc.vec.Vec.new]
        rw [this]
        exact c7.meansAll
      step with concatenate_tstrings_content h32 toks s1 _ pos val.«end» (Spec.nodesOf acc') g1 hr hp
        c1.2 (fun _ => by obtain ⟨_, h, h'⟩ := hsol; exact ⟨h, h'⟩) hmeans
        as ⟨r2, s2, d1, d2, d3, d4, d5⟩
      cases r2 with
      | Err e =>
        obtain ⟨e1, e2⟩ := d4 e rfl
        subst e1
        exact ⟨d1, g2.trans d2, trivial, trivial, trivial, e2⟩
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
        · refine ⟨.seq ([] ++ [.list (a :: rest)]), ?_, ?_⟩
          · rw [he2]
            exact plusN_ok st src toks .tstring [] pos.val val.«end».val a rest (by
              have := c10
              rw [hac] at this
              simpa using this)
          · refine ⟨_, strings_actions1 st _ _ pos.val _ _, ?_⟩
            rw [he2, ← hac]
            simpa using hmn

end seedbed_python.parser
