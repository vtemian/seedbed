import Proofs.Parser.Grow
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def Mono {V : Type} (F : Nat → Option (Spec.Res V)) : Prop := ∀ n m, n ≤ m → Spec.Le (F n) (F m)

def Agree (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (L : Prop) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok none => Eventually F .fail
  | .Ok (some hit) => ∃ t, Eventually F (.ok t hit.«end».val) ∧ Q t hit
  | .Err (.InvalidSyntax _) => Eventually F .error
  | .Err (.TooDeep _) => F f = none
  | .Err .TooLarge => L

def chooseNext {V : Type} (i : Nat) (rest : Option (Spec.Res V)) : Spec.Res V → Option (Spec.Res V)
  | .ok t q => some (.ok (.alt i t) q)
  | .fail => rest
  | .cutFail => some .fail
  | .error => some .error

def tailRes {V : Type} (k : Spec.PTree V → Spec.PTree V) : Spec.Res V → Option (Spec.Res V)
  | .ok t q => some (.ok (k t) q)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem eventually_unique {V : Type} {F : Nat → Option (Spec.Res V)} (hm : Mono F) {a a' : Spec.Res V}
    (h : Eventually F a) (n : Nat) (h' : F n = some a') : a' = a := by
  obtain ⟨n₀, hn⟩ := h
  have h1 := hm n (max n n₀) (Nat.le_max_left _ _) a' h'
  rw [hn _ (Nat.le_max_right _ _)] at h1
  exact (Option.some.inj h1).symm

theorem eventually_bind {α β : Type} {F : Nat → Option α} {G : Nat → α → Option β} {a : α} {b : β}
    (h : Eventually F a) (hg : Eventually (fun n => G n a) b) :
    Eventually (fun n => (F n).bind (G n)) b := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hg
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  simp only [hn n (by scalar_tac), Option.bind_some]
  exact hm n (by scalar_tac)

theorem eventually_const {α : Type} {F : Nat → Option α} {a : α} (h : ∀ n, F n = some a) :
    Eventually F a := ⟨0, fun n _ => h n⟩

theorem agree_first {Fa Fr : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agree Fa f (fun t hit => Q (.alt i t) hit) L r) (hne : r ≠ .Ok none) :
    Agree (fun n => (Fa n).bind (chooseNext i (Fr n))) f Q L r := by
  match r, h with
  | .Ok none, _ => exact absurd rfl hne
  | .Ok (some hit), ⟨t, ev, hq⟩ =>
    exact ⟨.alt i t, eventually_bind ev (eventually_const (fun _ => rfl)), hq⟩
  | .Err (.InvalidSyntax _), ev => exact eventually_bind ev (eventually_const (fun _ => rfl))
  | .Err (.TooDeep _), h =>
    show (Fa f).bind (chooseNext i (Fr f)) = none
    rw [show Fa f = none from h]
    rfl
  | .Err .TooLarge, h => exact h

theorem agree_next {Fa Fr : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hm : Mono Fa) (h1 : Eventually Fa .fail) (h2 : Agree Fr f Q L r) :
    Agree (fun n => (Fa n).bind (chooseNext i (Fr n))) f Q L r := by
  have ev : ∀ {x}, Eventually Fr x → Eventually (fun n => (Fa n).bind (chooseNext i (Fr n))) x :=
    fun hx => eventually_bind h1 hx
  match r, h2 with
  | .Ok none, h2 => exact ev h2
  | .Ok (some hit), ⟨t, e2, hq⟩ => exact ⟨t, ev e2, hq⟩
  | .Err (.InvalidSyntax _), h2 => exact ev h2
  | .Err (.TooDeep _), h2 =>
    show (Fa f).bind (chooseNext i (Fr f)) = none
    cases ha : Fa f with
    | none => rfl
    | some a =>
      rw [eventually_unique hm h1 f ha]
      exact h2
  | .Err .TooLarge, h2 => exact h2

theorem agree_last {Fa : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agree Fa f (fun t hit => Q (.alt i t) hit) L r) :
    Agree (fun n => (Fa n).bind (chooseNext i (some .fail))) f Q L r := by
  by_cases hr : r = .Ok none
  · subst hr
    exact eventually_bind h (eventually_const (fun _ => rfl))
  · exact agree_first h hr

theorem agree_tail {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat} {k : Spec.PTree Spec.Value → Spec.PTree Spec.Value}
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agree F f Q L r) (hq : ∀ t hit, Q t hit → Q' (k t) hit) :
    Agree (fun n => (F n).bind (tailRes k)) f Q' L r := by
  match r, h with
  | .Ok none, h => exact eventually_bind h (eventually_const (fun _ => rfl))
  | .Ok (some hit), ⟨t, ev, h⟩ => exact ⟨k t, eventually_bind ev (eventually_const (fun _ => rfl)), hq t hit h⟩
  | .Err (.InvalidSyntax _), h => exact eventually_bind h (eventually_const (fun _ => rfl))
  | .Err (.TooDeep _), h =>
    show (F f).bind (tailRes k) = none
    rw [show F f = none from h]
    rfl
  | .Err .TooLarge, h => exact h

theorem ev_run {src : List Nat} {toks : List Spec.Tok}
    {r : Spec.Rule} {q : Nat} {o : Spec.Outcome Spec.Value} (h : SpecAns src toks r q o) :
    Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] q r) (resOf o) := by
  obtain ⟨n₀, hn⟩ := h
  exact ⟨n₀, fun n h => run_of_parseRule (hn n h)⟩

theorem agree_of_agrees {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {q f : Nat} {nodes : View}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    {res : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agrees src toks r q f nodes res)
    (hq : ∀ v hit, Means nodes hit.value v → Q (.val (.node v)) hit) :
    Agree (fun n => Spec.run Spec.pythonGrammar src toks n [] q r) f Q (nodes.Big) res := by
  match res, h with
  | .Ok none, h => exact ev_run h
  | .Ok (some hit), ⟨v, h1, h2⟩ => exact ⟨_, ev_run h1, hq v hit h2⟩
  | .Err (.InvalidSyntax _), h => exact ev_run h
  | .Err (.TooDeep _), h => exact run_none_of_parseRule h
  | .Err .TooLarge, h => exact h

theorem round_of_agree {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {p f : Nat} {b : Spec.Res Spec.Value}
    {nodes : View} {C : Nat → Option (Spec.Res Spec.Value)}
    {res : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hC : ∀ n, roundOf src toks r p n b = (C n).map (Spec.ruleRes Spec.pythonGrammar src toks r p))
    (h : Agree C f (fun t hit => ∃ v, Spec.pythonGrammar.action src toks r p hit.«end».val t = .node v ∧
      Means nodes hit.value v) (nodes.Big) res) :
    RoundAgrees (roundOf src toks r p) b f nodes res := by
  have ev : ∀ {x}, Eventually C x →
      Eventually (fun n => roundOf src toks r p n b) (Spec.ruleRes Spec.pythonGrammar src toks r p x) := by
    intro x hx
    obtain ⟨n₀, hn⟩ := hx
    exact ⟨n₀, fun n h => by show roundOf src toks r p n b = _; rw [hC n, hn n h]; rfl⟩
  match res, h with
  | .Ok none, h => exact ev h
  | .Ok (some hit), ⟨t, h1, v, h2, h3⟩ =>
    refine ⟨v, ?_, h3⟩
    have := ev h1
    simp only [Spec.ruleRes, h2] at this
    exact this
  | .Err (.InvalidSyntax _), h => exact ev h
  | .Err (.TooDeep _), h =>
    show roundOf src toks r p f b = none
    rw [hC f, show C f = none from h]
    rfl
  | .Err .TooLarge, h => exact h

theorem execChoice_cons {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → R → Option (Spec.Res V)) (seeds : Spec.Seeds R V) (a : Spec.Peg R)
    (rest : List (Spec.Peg R)) (i p : Nat) :
    Spec.execChoice src toks call seeds (a :: rest) i p =
      (Spec.exec src toks call seeds a p).bind
        (chooseNext i (Spec.execChoice src toks call seeds rest (i + 1) p)) := by
  simp only [Spec.execChoice]
  congr 1

theorem binop_means (l : View) (id left right : tree.NodeId) (op : tree.Operator)
    (range : text.TextRange) (lv rv : Spec.Node) (hid : id.val = l.nodes.length) (hl : Means l left lv)
    (hr : Means l right rv) :
    Means (l.push ⟨.Expr (.BinOp left op right), range⟩) id (.binOp lv op rv (specSpan range)) := by
  obtain ⟨k1, h1⟩ := hl
  obtain ⟨k2, h2⟩ := hr
  refine ⟨max k1 k2 + 1, ?_⟩
  have e1 : meaning ⟨l.nodes ++ [⟨.Expr (.BinOp left op right), range⟩], l.lists, l.ops, l.olists, l.ids⟩ (max k1 k2) left =
      some lv := meaning_le_gen (View.Sub.push l ⟨.Expr (.BinOp left op right), range⟩) k1 (max k1 k2)
    (Nat.le_max_left _ _) left lv h1
  have e2 : meaning ⟨l.nodes ++ [⟨.Expr (.BinOp left op right), range⟩], l.lists, l.ops, l.olists, l.ids⟩ (max k1 k2) right =
      some rv := meaning_le_gen (View.Sub.push l ⟨.Expr (.BinOp left op right), range⟩) k2 (max k1 k2)
    (Nat.le_max_right _ _) right rv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, e1, e2]
  rfl

theorem seedOk_cases {nodes : View} {b : Spec.Res Spec.Value} {e : Memo}
    (h : SeedOk nodes b e) : (e = .NoMatch ∧ b = .fail) ∨
      ∃ v node q, e = .Matched node q ∧ b = .ok (.val (.node v)) q.val ∧ Means nodes node v := by
  match b, e, h with
  | .fail, .NoMatch, _ => exact Or.inl ⟨rfl, rfl⟩
  | .ok (.val (.node v)) q, .Matched node e, ⟨h1, h2⟩ =>
    subst h1
    exact Or.inr ⟨v, node, e, rfl, rfl, h2⟩

theorem IfOk.and {T E : Type} {r : core.result.Result T E} {A B : Prop} (ha : IfOk r A) (hb : IfOk r B) :
    IfOk r (A ∧ B) := by
  cases r with
  | Ok _ => exact ⟨ha, hb⟩
  | Err _ => trivial

theorem BinKind.ne_eof {k : token.TokenKind} (hk : BinKind k) : k ≠ .EndOfFile := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def parseLR (m : Memoized) (src : Slice U8) (s : Parser) (pos x : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let r ← descend s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => left_recursive src s pos val m
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

theorem parseLR_seeded (m : Memoized) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : 0 < x.val)
    (hl : pos.val < s.memo.val.length) (hu : memoAt s.memo.val[pos.val] m ≠ .Unknown) :
    parseLR m src s pos x ⦃ r s' => r = memoRes (memoAt s.memo.val[pos.val] m) ∧ s' = s ⦄ := by
  unfold parseLR
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      unfold left_recursive
      step with memo_get_exact as ⟨mm, hm1, hm2⟩
      have hmm := hm1 hl
      subst hmm
      split
      · rename_i h
        exact absurd h hu
      · step*
      · step*
  · exact absurd hb0 (by scalar_tac)

theorem parseLR_zero (m : Memoized) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    parseLR m src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold parseLR
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · scalar_tac
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        simp_all [resErr]

section
variable (src : List Nat) (toks : List Spec.Tok)
  (R : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value)

def binAlt (N : Spec.Rule) (op : token.TokenKind) : Spec.Peg Spec.Rule :=
  .seq [.ref R, .tok op, .ref N]

def passAlt (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq [.ref N]

def bx (n : Nat) (e : Spec.Peg Spec.Rule) : Option (Spec.Res Spec.Value) :=
  Spec.exec src toks (Spec.run Spec.pythonGrammar src toks n [(R, p, b)]) [(R, p, b)] e p

theorem bx_mono (e : Spec.Peg Spec.Rule) : Mono (fun n => bx src toks R p b n e) :=
  fun n m h => Spec.exec_le src toks (fun q r' => Spec.run_le src toks Spec.pythonGrammar n m h _ q r') _ e p

theorem keep_nil (g : Spec.Grammar Spec.Rule Spec.Value) (N R : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value)
    (h : g.leader N ≠ some R) : g.keep N [(R, p, b)] = [] := by
  unfold Spec.Grammar.keep
  cases hl : g.leader N with
  | none => rfl
  | some l =>
    by_cases hRl : R = l
    · subst hRl
      exact absurd hl h
    · simp [List.filter, hRl]

theorem N_drop (N : Spec.Rule) (hN : Spec.pythonGrammar.leader N ≠ some R) (n q : Nat) :
    Spec.run Spec.pythonGrammar src toks n [(R, p, b)] q N =
      Spec.run Spec.pythonGrammar src toks n [] q N :=
  Spec.run_drop src toks _ (keep_nil _ N R p b hN) q

theorem binAlt_fail (N : Spec.Rule) (op : token.TokenKind) (n : Nat) :
    bx src toks R p .fail n (binAlt R N op) = some .fail := by
  simp [bx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor]

theorem binAlt_no (N : Spec.Rule) (op : token.TokenKind) (n q : Nat) (t : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks q ≠ some op) : bx src toks R p (.ok t q) n (binAlt R N op) = some .fail := by
  simp [bx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, Spec.Peg.isCut]

theorem binAlt_yes (N : Spec.Rule) (hN : Spec.pythonGrammar.leader N ≠ some R) (hRN : R ≠ N)
    (op : token.TokenKind) (n q : Nat) (t : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks q = some op) : bx src toks R p (.ok t q) n (binAlt R N op) =
      (Spec.run Spec.pythonGrammar src toks n [] (q + 1) N).bind
        (tailRes (fun tr => .seq [t, .tok q, tr])) := by
  simp only [bx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.Peg.isCut]
  simp only [and_self, ↓reduceIte, Option.bind_some, Bool.or_false, List.nil_append,
    List.cons_append, reduceCtorEq, false_and, N_drop src toks R p _ N hN, hRN]
  rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
  congr 1

theorem passAlt_exec (N : Spec.Rule) (hN : Spec.pythonGrammar.leader N ≠ some R) (hRN : R ≠ N) (n : Nat) :
    bx src toks R p b n (passAlt N) =
      (Spec.run Spec.pythonGrammar src toks n [] p N).bind (tailRes (fun tr => .seq [tr])) := by
  simp only [bx, passAlt, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, false_and, ↓reduceIte, List.nil_append, N_drop src toks R p _ N hN, hRN]
  congr 1

end

theorem action_bin (toks : List Spec.Tok) (R : Spec.Rule) (ops : List tree.Operator)
    (hs : ∀ src toks p q t, Spec.spineAction src toks R p q t = Spec.binaryRule (Spec.extra toks p q) ops t)
    (p q k i : Nat) (bop : tree.Operator) (l r : Spec.Node) (hi : ops[i]? = some bop) :
    Spec.pythonGrammar.action src toks R p q (.alt i (.seq [.val (.node l), .tok k, .val (.node r)])) =
      .node (.binOp l bop r (Spec.extra toks p q)) := by
  simp [grammar_action, hs, Spec.binaryRule, hi, Spec.binary]

theorem action_pass (toks : List Spec.Tok) (R : Spec.Rule) (ops : List tree.Operator)
    (hs : ∀ src toks p q t, Spec.spineAction src toks R p q t = Spec.binaryRule (Spec.extra toks p q) ops t)
    (p q i : Nat) (v : Spec.Node) (hi : ops[i]? = none) :
    Spec.pythonGrammar.action src toks R p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, hs, Spec.binaryRule, hi, Spec.passOn]

def chainTo {V : Type} : List (Option (Spec.Res V)) → Nat → Option (Spec.Res V) → Option (Spec.Res V)
  | [], i, last => last.bind (chooseNext i (some .fail))
  | a :: l, i, last => a.bind (chooseNext i (chainTo l (i + 1) last))

theorem chainTo_none {V : Type} (alts : List (Option (Spec.Res V))) (i : Nat) (last : Option (Spec.Res V))
    (h : ∀ a ∈ alts, a = some .fail ∨ a = none) (hl : last = none) : chainTo alts i last = none := by
  induction alts generalizing i with
  | nil => simp [chainTo, hl]
  | cons a l ih =>
    rcases h a (List.mem_cons_self) with rfl | rfl
    · simp only [chainTo, Option.bind_some, chooseNext]
      exact ih (i + 1) (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    · simp [chainTo]

section
variable (src : List Nat) (toks : List Spec.Tok)
  (R N : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value)

theorem passAlt_zero (hN : Spec.pythonGrammar.leader N ≠ some R) (hRN : R ≠ N) :
    bx src toks R p b 0 (passAlt N) = none := by
  rw [passAlt_exec src toks R p b N hN hRN 0]
  rfl

end

structure BinAlt where
  op : token.TokenKind
  bop : tree.Operator

theorem execChoice_chain {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → R → Option (Spec.Res V)) (seeds : Spec.Seeds R V) (last : Spec.Peg R) (p : Nat) :
    ∀ (alts : List (Spec.Peg R)) (i : Nat), Spec.execChoice src toks call seeds (alts ++ [last]) i p =
      chainTo (alts.map fun a => Spec.exec src toks call seeds a p) i (Spec.exec src toks call seeds last p) := by
  intro alts
  induction alts with
  | nil =>
    intro i
    simp only [List.nil_append, execChoice_cons, chainTo, List.map_nil]
    rfl
  | cons a l ih =>
    intro i
    simp only [List.cons_append, execChoice_cons, chainTo, List.map_cons, ih]

theorem round_chain (src : List Nat) (toks : List Spec.Tok) (R N : Spec.Rule)
    (p : Nat) (b : Spec.Res Spec.Value) (alts : List BinAlt)
    (hbody : Spec.pythonGrammar.body R = .choice (alts.map (fun a => binAlt R N a.op) ++ [passAlt N])) (n : Nat) :
    roundOf src toks R p n b = (chainTo (alts.map fun a => bx src toks R p b n (binAlt R N a.op)) 0
      (bx src toks R p b n (passAlt N))).map (Spec.ruleRes Spec.pythonGrammar src toks R p) := by
  simp only [roundOf, hbody, Spec.exec, execChoice_chain, List.map_map]
  rfl

end seedbed_python.parser
