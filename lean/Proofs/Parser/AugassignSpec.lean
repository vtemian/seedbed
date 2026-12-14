import Proofs.Parser.AugassignStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def augAlts : List (Spec.Peg Spec.Rule) := (augTable.take 12).map (fun a => .seq [.tok a.1])

def augLast : Spec.Peg Spec.Rule := .seq [.tok .DoubleSlashEqual]

theorem augassign_body (st : Spec.Stubs) : (Spec.grammar st).body .augassign =
    .choice (augAlts ++ [augLast]) := rfl

theorem augassign_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .augassign = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem augassign_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q j k : Nat) (o : tree.Operator)
    (ho : Spec.augassignOperators[j]? = some o) :
    (Spec.grammar st).action src toks .augassign p q (.alt j (.seq [.tok k])) = .op o := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.augassignAction, ho]

theorem augFind_get : ∀ (l : List (token.TokenKind × tree.Operator)) (k : token.TokenKind) (i j : Nat)
    (o : tree.Operator), augFind l k i = some (j, o) → i ≤ j ∧ (l.map Prod.snd)[j - i]? = some o ∧
      (k, o) ∈ l := by
  intro l
  induction l with
  | nil => intro k i j o h; simp [augFind] at h
  | cons a l ih =>
    intro k i j o h
    obtain ⟨a1, a2⟩ := a
    by_cases hk : a1 = k
    · simp only [augFind, hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hk]
    · simp only [augFind, hk, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih k (i + 1) j o h
      refine ⟨by scalar_tac, ?_, List.mem_cons_of_mem _ h3⟩
      have : j - i = (j - (i + 1)) + 1 := by scalar_tac
      simp [this, h2]

theorem aug_chain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (k : token.TokenKind) (hk : Spec.kindAt toks p = some k) :
    ∀ (l : List (token.TokenKind × tree.Operator)) (kl : token.TokenKind × tree.Operator) (i : Nat),
    chainTo ((l.map (fun a => Spec.Peg.seq [.tok a.1])).map (cx st src toks p n)) i
      (cx st src toks p n (.seq [.tok kl.1])) =
      match augFind (l ++ [kl]) k i with
      | some (j, _) => some (.ok (.alt j (.seq [.tok p])) (p + 1))
      | none => some .fail := by
  intro l
  induction l with
  | nil =>
    intro kl i
    by_cases h : kl.1 = k
    · simp [chainTo, cx_seq, SQ_tok, SQ_nil, hk, augFind, chooseNext, h]
    · have h' : ¬ k = kl.1 := fun e => h e.symm
      simp [chainTo, cx_seq, SQ_tok, hk, augFind, chooseNext, h, h']
  | cons a l ih =>
    intro kl i
    rw [List.map_cons, List.map_cons, chainTo, ih kl (i + 1)]
    by_cases h : a.1 = k
    · simp [cx_seq, SQ_tok, SQ_nil, hk, augFind, chooseNext, h]
    · have h' : ¬ k = a.1 := fun e => h e.symm
      simp [cx_seq, SQ_tok, hk, augFind, chooseNext, h, h']

theorem aug_run (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    Spec.run (Spec.grammar st) src toks (n + 1) [] p .augassign =
      (chainTo (augAlts.map (cx st src toks p n)) 0 (cx st src toks p n augLast)).map
        (Spec.ruleRes (Spec.grammar st) src toks .augassign p) :=
  chain_run st src toks .augassign p augAlts augLast (augassign_not_leftRec st) (augassign_body st) n

theorem aug_chain_table (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (k : token.TokenKind) (hk : Spec.kindAt toks p = some k) :
    chainTo (augAlts.map (cx st src toks p n)) 0 (cx st src toks p n augLast) =
      match augFind augTable k 0 with
      | some (j, _) => some (.ok (.alt j (.seq [.tok p])) (p + 1))
      | none => some .fail :=
  aug_chain st src toks p n k hk (augTable.take 12) (.DoubleSlashEqual, .FloorDiv) 0

theorem aug_layout (k : token.TokenKind) (o : tree.Operator) (h : (k, o) ∈ augTable) :
    Spec.isLayoutKind k = false := by
  simp only [augTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem aug_ops : Spec.augassignOperators = augTable.map Prod.snd := rfl

theorem parse_augassign_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) : AugassignSpec st toks src b := by
  unfold AugassignSpec
  rw [parse_augassign_eq]
  intro seeds s pos he hfit hg hp hml hm hms
  have ht := hg.1
  have hlt : pos.val < s.tokens.val.length := by rw [ht]; exact hp
  have hk : Spec.kindAt (specToks toks) pos.val = some (toks.val[pos.val]'hp).kind :=
    kindAt_of_at toks s pos.val _ ht hlt (by subst ht; rfl)
  have hR := aug_rust toks src s pos b ht hp augTable (fun _ h => h) 0
  refine WP.spec_mono hR ?_
  rintro ⟨r, s1⟩ ⟨h1, hres⟩
  subst h1
  have hchain := fun n => aug_chain_table st (specSrc src) (specToks toks) pos.val n _ hk
  cases hf : augFind augTable (toks.val[pos.val]'hp).kind 0 with
  | none =>
    rw [hf] at hres
    simp only [] at hres
    subst hres
    refine ⟨hg, Grow.refl _, trivial, trivial, hm, ?_, hms⟩
    refine agreesG_of_chain st (specSrc src) (specToks toks) .augassign pos.val _
      (fun n => aug_run st _ _ _ n) _ (b.val / 2) (b.val / 2) (Nat.le_succ _) _ ?_
    exact eventually_const (fun n => by rw [hchain n, hf])
  | some jo =>
    obtain ⟨j, o⟩ := jo
    rw [hf] at hres
    obtain ⟨i1, hi1, rfl⟩ := hres
    obtain ⟨-, hget, hmem⟩ := augFind_get _ _ _ _ _ hf
    have hlay := aug_layout _ _ hmem
    have hop : Spec.augassignOperators[j]? = some o := by
      rw [aug_ops]
      simpa using hget
    refine ⟨hg, Grow.refl _, ⟨by scalar_tac, by scalar_tac, trivial⟩,
      ⟨by scalar_tac, by scalar_tac, ?_⟩, hm, ?_, hms⟩
    · have : i1.val - 1 = pos.val := by scalar_tac
      simp only [this]
      exact hlay
    · refine agreesG_of_chain st (specSrc src) (specToks toks) .augassign pos.val _
        (fun n => aug_run st _ _ _ n) _ (b.val / 2) (b.val / 2) (Nat.le_succ _) _ ?_
      refine ⟨_, eventually_const (fun n => by rw [hchain n, hf, hi1]), Spec.Value.op o,
        augassign_action st _ _ _ _ _ _ hop, rfl⟩

end seedbed_python.parser
