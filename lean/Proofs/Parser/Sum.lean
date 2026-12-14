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

theorem ev_run {st : Spec.Stubs} {src : List Nat} {toks : List Spec.Tok}
    {r : Spec.Rule} {q : Nat} {o : Spec.Outcome Spec.Value} (h : SpecAns st src toks r q o) :
    Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q r) (resOf o) := by
  obtain ⟨n₀, hn⟩ := h
  exact ⟨n₀, fun n h => run_of_parseRule (hn n h)⟩

theorem agree_of_agrees {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {q f : Nat} {nodes : View}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    {res : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agrees st src toks r q f nodes res)
    (hq : ∀ v hit, Means nodes hit.value v → Q (.val (.node v)) hit) :
    Agree (fun n => Spec.run (Spec.grammar st) src toks n [] q r) f Q (nodes.Big) res := by
  match res, h with
  | .Ok none, h => exact ev_run h
  | .Ok (some hit), ⟨v, h1, h2⟩ => exact ⟨_, ev_run h1, hq v hit h2⟩
  | .Err (.InvalidSyntax _), h => exact ev_run h
  | .Err (.TooDeep _), h => exact run_none_of_parseRule h
  | .Err .TooLarge, h => exact h

theorem round_of_agree {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {p f : Nat} {b : Spec.Res Spec.Value}
    {nodes : View} {C : Nat → Option (Spec.Res Spec.Value)}
    {res : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hC : ∀ n, roundOf st src toks r p n b = (C n).map (Spec.ruleRes (Spec.grammar st) src toks r p))
    (h : Agree C f (fun t hit => ∃ v, (Spec.grammar st).action src toks r p hit.«end».val t = .node v ∧
      Means nodes hit.value v) (nodes.Big) res) :
    RoundAgrees (roundOf st src toks r p) b f nodes res := by
  have ev : ∀ {x}, Eventually C x →
      Eventually (fun n => roundOf st src toks r p n b) (Spec.ruleRes (Spec.grammar st) src toks r p x) := by
    intro x hx
    obtain ⟨n₀, hn⟩ := hx
    exact ⟨n₀, fun n h => by show roundOf st src toks r p n b = _; rw [hC n, hn n h]; rfl⟩
  match res, h with
  | .Ok none, h => exact ev h
  | .Ok (some hit), ⟨t, h1, v, h2, h3⟩ =>
    refine ⟨v, ?_, h3⟩
    have := ev h1
    simp only [Spec.ruleRes, h2] at this
    exact this
  | .Err (.InvalidSyntax _), h => exact ev h
  | .Err (.TooDeep _), h =>
    show roundOf st src toks r p f b = none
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

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
  (p : Nat) (b : Spec.Res Spec.Value)

def sumAlt (op : token.TokenKind) : Spec.Peg Spec.Rule := .seq [.ref .sum, .tok op, .ref .term]

def termAlt : Spec.Peg Spec.Rule := .seq [.ref .term]

def sx (n : Nat) (e : Spec.Peg Spec.Rule) : Option (Spec.Res Spec.Value) :=
  Spec.exec src toks (Spec.run (Spec.grammar st) src toks n [(.sum, p, b)]) [(.sum, p, b)] e p

theorem sx_mono (e : Spec.Peg Spec.Rule) : Mono (fun n => sx st src toks p b n e) :=
  fun n m h => Spec.exec_le src toks (fun q r' => Spec.run_le src toks (Spec.grammar st) n m h _ q r') _ e p

theorem term_drop (n q : Nat) :
    Spec.run (Spec.grammar st) src toks n [(.sum, p, b)] q .term =
      Spec.run (Spec.grammar st) src toks n [] q .term :=
  Spec.run_drop src toks _ (by simp [Spec.Grammar.keep, grammar_leader, Spec.Rule.isStub, Spec.Rule.written,
    Spec.Rule.leader]) q

theorem sum_round (n : Nat) : roundOf st src toks .sum p n b =
    ((sx st src toks p b n (sumAlt .Plus)).bind (chooseNext 0 ((sx st src toks p b n (sumAlt .Minus)).bind
      (chooseNext 1 ((sx st src toks p b n termAlt).bind (chooseNext 2 (some .fail))))))).map
      (Spec.ruleRes (Spec.grammar st) src toks .sum p) := by
  simp only [roundOf, grammar_body, Spec.spine, Spec.Rule.written, Spec.Body.sum, Spec.Body.rule,
    List.map, Spec.exec, execChoice_cons, sx, sumAlt, termAlt]
  rfl

theorem sumAlt_fail (op : token.TokenKind) (n : Nat) :
    sx st src toks p .fail n (sumAlt op) = some .fail := by
  simp [sx, sumAlt, Spec.exec, Spec.execSeq, Spec.seedFor]

theorem sumAlt_no (op : token.TokenKind) (n q : Nat) (t : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks q ≠ some op) : sx st src toks p (.ok t q) n (sumAlt op) = some .fail := by
  simp [sx, sumAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, Spec.Peg.isCut]

theorem sumAlt_yes (op : token.TokenKind) (n q : Nat) (t : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks q = some op) : sx st src toks p (.ok t q) n (sumAlt op) =
      (Spec.run (Spec.grammar st) src toks n [] (q + 1) .term).bind
        (tailRes (fun tr => .seq [t, .tok q, tr])) := by
  simp only [sx, sumAlt, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.Peg.isCut]
  simp only [and_self, ↓reduceIte, Option.bind_some, Bool.or_false, List.nil_append,
    List.cons_append, reduceCtorEq, false_and, term_drop]
  rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
  congr 1

theorem termAlt_exec (n : Nat) : sx st src toks p b n termAlt =
    (Spec.run (Spec.grammar st) src toks n [] p .term).bind (tailRes (fun tr => .seq [tr])) := by
  simp only [sx, termAlt, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, false_and, ↓reduceIte, List.nil_append, term_drop]
  congr 1

theorem sum_action_bin (q k : Nat) (l r : Spec.Node) (i : Nat) (op : tree.Operator)
    (hi : [tree.Operator.Add, tree.Operator.Sub][i]? = some op) :
    (Spec.grammar st).action src toks .sum p q (.alt i (.seq [.val (.node l), .tok k, .val (.node r)])) =
      .node (.binOp l op r (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.binaryRule, hi,
    Spec.binary]

theorem sum_action_term (q : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .sum p q (.alt 2 (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.binaryRule,
    Spec.passOn]

end

def SumQ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (p : Nat) (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, (Spec.grammar st).action src toks .sum p hit.«end».val t = .node v ∧ Means nodes hit.value v

theorem binop_means (l : View) (id left right : tree.NodeId) (op : tree.Operator)
    (range : text.TextRange) (lv rv : Spec.Node) (hid : id.val = l.nodes.length) (hl : Means l left lv)
    (hr : Means l right rv) :
    Means (l.push ⟨.Expr (.BinOp left op right), range⟩) id (.binOp lv op rv (specSpan range)) := by
  obtain ⟨k1, h1⟩ := hl
  obtain ⟨k2, h2⟩ := hr
  refine ⟨max k1 k2 + 1, ?_⟩
  have e1 : meaning ⟨l.nodes ++ [⟨.Expr (.BinOp left op right), range⟩], l.lists, l.ops, l.olists⟩ (max k1 k2) left =
      some lv := meaning_le_gen (View.Sub.push l ⟨.Expr (.BinOp left op right), range⟩) k1 (max k1 k2)
    (Nat.le_max_left _ _) left lv h1
  have e2 : meaning ⟨l.nodes ++ [⟨.Expr (.BinOp left op right), range⟩], l.lists, l.ops, l.olists⟩ (max k1 k2) right =
      some rv := meaning_le_gen (View.Sub.push l ⟨.Expr (.BinOp left op right), range⟩) k2 (max k1 k2)
    (Nat.le_max_right _ _) right rv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, e1, e2]
  rfl

theorem parse_sum_seeded (src : Slice U8) (s : Parser) (pos x : Usize) (hx : 0 < x.val)
    (hl : pos.val < s.memo.val.length) (hu : memoAt s.memo.val[pos.val] .Sum ≠ .Unknown) :
    expression.parse_sum src s pos x ⦃ r s' => r = memoRes (memoAt s.memo.val[pos.val] .Sum) ∧
      s' = s ⦄ := by
  unfold expression.parse_sum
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

theorem binary_left_sum (src : Slice U8) (s : Parser) (pos x : Usize) (which : expression.Binary)
    (hw : which = .Add ∨ which = .Subtract) :
    expression.binary_left src s pos x which = expression.parse_sum src s pos x := by
  rcases hw with rfl | rfl <;> simp [expression.binary_left]

theorem parse_sum_zero (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    expression.parse_sum src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold expression.parse_sum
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

theorem binary_zero (src : Slice U8) (s : Parser) (pos x : Usize) (which : expression.Binary)
    (hw : which = .Add ∨ which = .Subtract) (hx : x.val = 0) :
    expression.binary src s pos x which ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold expression.binary
  rw [binary_left_sum src s pos x which hw]
  step with parse_sum_zero src s pos x hx as ⟨r, s1, h1, o, h2⟩
  subst h1 h2
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue y => simp [unbranch] at hcf
  | Break e =>
    cases e with
    | Ok y => exact nomatch y
    | Err e =>
      simp [unbranch] at hcf
      subst hcf
      step*
      simp_all [resErr]

theorem seedOk_cases {nodes : View} {b : Spec.Res Spec.Value} {e : Memo}
    (h : SeedOk nodes b e) : (e = .NoMatch ∧ b = .fail) ∨
      ∃ v node q, e = .Matched node q ∧ b = .ok (.val (.node v)) q.val ∧ Means nodes node v := by
  match b, e, h with
  | .fail, .NoMatch, _ => exact Or.inl ⟨rfl, rfl⟩
  | .ok (.val (.node v)) q, .Matched node e, ⟨h1, h2⟩ =>
    subst h1
    exact Or.inr ⟨v, node, e, rfl, rfl, h2⟩

theorem binary_token_exact (which : expression.Binary) (op : token.TokenKind)
    (hw : (which = .Add ∧ op = .Plus) ∨ (which = .Subtract ∧ op = .Minus)) :
    expression.binary_token which ⦃ k => k = op ⦄ := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [expression.binary_token]

theorem binary_operator_exact (which : expression.Binary) (bop : tree.Operator)
    (hw : (which = .Add ∧ bop = .Add) ∨ (which = .Subtract ∧ bop = .Sub)) :
    expression.binary_operator which ⦃ k => k = bop ⦄ := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [expression.binary_operator]

theorem binary_right_sum (src : Slice U8) (s : Parser) (pos x : Usize) (which : expression.Binary)
    (hw : which = .Add ∨ which = .Subtract) :
    expression.binary_right src s pos x which = expression.parse_term src s pos x := by
  rcases hw with rfl | rfl <;> simp [expression.binary_right]

theorem binary_sum_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (b : Spec.Res Spec.Value) (s : Parser) (pos x : Usize)
    (which : expression.Binary) (op : token.TokenKind) (bop : tree.Operator) (i : Nat)
    (hw : (which = .Add ∧ op = .Plus ∧ bop = .Add ∧ i = 0) ∨
      (which = .Subtract ∧ op = .Minus ∧ bop = .Sub ∧ i = 1))
    (hx : 0 < x.val) (he : EndsEof toks) (hr : Room toks) (hfit : SeedsFit .sum seeds pos.val)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds .Sum pos.val b) (viewOf s)
      s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hT : RuleSpec st toks src .term expression.parse_term x) :
    expression.binary src s pos x which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds .Sum pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      Agree (fun n => sx st (specSrc src) (specToks toks) pos.val b n (sumAlt op)) (x.val / 2)
        (fun t hit => SumQ st (specSrc src) (specToks toks) pos.val (viewOf s') (.alt i t) hit)
        (viewOf s').Big r ⦄ := by
  have ht := hg.1
  have hl : pos.val < s.memo.val.length := by rw [hml]; exact hp
  have hseed := hm.2 pos.val hl .Sum
  simp only [addSeed, and_self, ↓reduceIte] at hseed
  have hfits := hg.2 pos.val hl .Sum
  have hsolid := hms pos.val hl .Sum
  have hop : op = .Plus ∨ op = .Minus ∨ op = .Tilde := by
    rcases hw with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp
  have hne : op ≠ .EndOfFile := by rcases hw with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp
  have hbi : [tree.Operator.Add, tree.Operator.Sub][i]? = some bop := by
    rcases hw with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;> rfl
  have hw2 : which = .Add ∨ which = .Subtract := by rcases hw with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  unfold expression.binary
  rw [binary_left_sum src s pos x which hw2]
  rcases seedOk_cases hseed with ⟨hE, rfl⟩ | ⟨lv, node, q, hE, rfl, hmv⟩
  · step with parse_sum_seeded src s pos x hx hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
    rw [hE] at h1
    simp only [memoRes] at h1
    subst h1
    subst s1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      step*
      subst_vars
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => sumAlt_fail st _ _ _ op n)⟩
  · rw [hE] at hfits
    have hsol := hsolid node q hE
    obtain ⟨hn0, hpq, hqle⟩ := hfits
    step with parse_sum_seeded src s pos x hx hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
    rw [hE] at h1
    simp only [memoRes] at h1
    subst h1
    subst s1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      step with binary_token_exact which op (by rcases hw with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp [h1, h2])
        as ⟨tk, htk⟩
      subst tk
      step with at_unary_spec s q op hop as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s q.val op ht hlt hk
        have hF : (fun n => sx st (specSrc src) (specToks toks) pos.val (.ok (.val (.node lv)) q.val) n
            (sumAlt op)) = fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (q.val + 1)
              .term).bind (tailRes (fun tr => .seq [.val (.node lv), .tok q.val, tr])) :=
          funext (fun n => sumAlt_yes st _ _ _ op n q.val _ hk')
        have hnext := next_lt_at he ht hlt hk hne
        step as ⟨i1, hi1⟩
        rw [binary_right_sum src s i1 x which hw2]
        step with hT (addSeed seeds .Sum pos.val (.ok (.val (.node lv)) q.val)) s i1 he
          (SeedsFit.later (SeedsFit.add (rule := (.term : Spec.Rule)) _ hfit (by simp [rank, specRule]))
            (by scalar_tac)) hg
          (by scalar_tac) hml hm hms as ⟨r2, s2, hpost⟩
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hpost
        rw [hi1] at g6
        have hA := agree_tail (k := fun tr => .seq [.val (.node lv), .tok q.val, tr])
          (Q' := fun _ _ => True) (agree_of_agrees g6 (Q := fun _ _ => True) (fun _ _ _ => trivial))
          (fun _ _ _ => trivial)
        rw [← hF] at hA
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            subst_vars
            refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
            cases err <;> exact hA
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
          | some right =>
            simp only []
            step with binary_operator_exact which bop
              (by rcases hw with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ <;> simp [h1, h3]) as ⟨o, ho⟩
            subst o
            have hlt2 : pos.val < right.«end».val := by have := g3.1; scalar_tac
            step with finish_range toks s2 _ pos right.«end» g1 hr hlt2 g3.2.1 as
              ⟨r3, s3, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
            · obtain ⟨rv, hsa, hmr⟩ := g6
              obtain ⟨hs0, hs1, hs2⟩ := g4
              refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
                .seq [.val (.node lv), .tok q.val, .val (.node rv)], ?_, ?_⟩
              · rw [hF]
                exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
              · refine ⟨.binOp lv bop rv (Spec.extra (specToks toks) pos.val right.«end».val),
                  sum_action_bin st _ _ pos.val _ _ _ _ _ _ hbi, ?_⟩
                rw [extra_range toks pos.val right.«end».val hpl hel hs0 hs2, hn]
                exact binop_means (viewOf s2) _ _ _ _ _ _ _ hid (hmv.grow g2.2) hmr
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => sumAlt_no st _ _ _
          op n q.val _ (kindAt_of_not_at toks s q.val _ ht (fun h => hb (hbb.mpr h))))⟩

theorem IfOk.and {T E : Type} {r : core.result.Result T E} {A B : Prop} (ha : IfOk r A) (hb : IfOk r B) :
    IfOk r (A ∧ B) := by
  cases r with
  | Ok _ => exact ⟨ha, hb⟩
  | Err _ => trivial

theorem round_sum_zero (st : Spec.Stubs) (src : List Nat)
    (toks : List Spec.Tok) (p : Nat) (b : Spec.Res Spec.Value) (hb : b = .fail ∨ ∃ t q, b = .ok t q) :
    roundOf st src toks .sum p 0 b = none := by
  rw [sum_round]
  have h3 : sx st src toks p b 0 termAlt = none := by rw [termAlt_exec]; rfl
  have hr0 : ∀ q, Spec.run (Spec.grammar st) src toks 0 [] q .term = none := fun _ => rfl
  rcases hb with rfl | ⟨t, q, rfl⟩
  · simp [sumAlt_fail, chooseNext, h3]
  · by_cases hk1 : Spec.kindAt toks q = some .Plus
    · simp [sumAlt_yes _ _ _ _ _ _ _ _ hk1, hr0]
    · by_cases hk2 : Spec.kindAt toks q = some .Minus
      · simp [sumAlt_no _ _ _ _ _ _ _ _ hk1, sumAlt_yes _ _ _ _ _ _ _ _ hk2, chooseNext, hr0]
      · simp [sumAlt_no _ _ _ _ _ _ _ _ hk1, sumAlt_no _ _ _ _ _ _ _ _ hk2, chooseNext, h3]

theorem sum_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (b : Spec.Res Spec.Value) (s : Parser) (pos x : Usize)
    (he : EndsEof toks) (hr : Room toks) (hfit : SeedsFit .sum seeds pos.val)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds .Sum pos.val b) (viewOf s)
      s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hT : RuleSpec st toks src .term expression.parse_term x) :
    expression.sum_raw src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds .Sum pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      RoundAgrees (roundOf st (specSrc src) (specToks toks) .sum pos.val) b (x.val / 2) (viewOf s') r ⦄ := by
  have hl : pos.val < s.memo.val.length := by rw [hml]; exact hp
  have hseed := hm.2 pos.val hl .Sum
  simp only [addSeed, and_self, ↓reduceIte] at hseed
  have hb : b = .fail ∨ ∃ t q, b = .ok t q := by
    rcases seedOk_cases hseed with ⟨-, rfl⟩ | ⟨v, node, q, -, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  unfold expression.sum_raw
  by_cases hx : x.val = 0
  · step with binary_zero src s pos x .Add (Or.inl rfl) hx as ⟨r1, s1, h1, o, h2⟩
    subst s1
    subst h2
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_⟩
        show roundOf st (specSrc src) (specToks toks) .sum pos.val (x.val / 2) b = none
        rw [hx]
        exact round_sum_zero st _ _ _ b hb
  · have hx' : 0 < x.val := by scalar_tac
    step with binary_sum_step st toks src seeds b s pos x .Add .Plus .Add 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      hx' he hr hfit hg hp hml hm hms hT as ⟨r1, s1, a1, a2, a3, a4, a5, a6⟩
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
        exact ⟨a1, a2, trivial, trivial, trivial, round_of_agree (fun n => sum_round st _ _ _ _ n)
          (agree_first a6 (by simp [resErr]))⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | some hit =>
        simp only [WP.spec_ok]
        exact ⟨a1, a2, a3, a4, a5, round_of_agree (fun n => sum_round st _ _ _ _ n)
          (agree_first a6 (by simp))⟩
      | none =>
        simp only []
        step with binary_sum_step st toks src seeds b s1 pos x .Subtract .Minus .Sub 1
          (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hx' he hr hfit a1 hp (by rw [a2.1]; exact hml) a5.1 a5.2 hT as
          ⟨r2, s2, b1, b2, b3, b4, b5, b6⟩
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            exact ⟨b1, a2.trans b2, trivial, trivial, trivial, round_of_agree
              (fun n => sum_round st _ _ _ _ n) (agree_next (sx_mono st _ _ _ _ _) a6
                (agree_first b6 (by simp [resErr])))⟩
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | some hit =>
            simp only [WP.spec_ok]
            exact ⟨b1, a2.trans b2, b3, b4, b5, round_of_agree (fun n => sum_round st _ _ _ _ n)
              (agree_next (sx_mono st _ _ _ _ _) a6 (agree_first b6 (by simp)))⟩
          | none =>
            simp only []
            step with hT (addSeed seeds .Sum pos.val b) s2 pos he
              (SeedsFit.add (rule := (.term : Spec.Rule)) _ hfit (by simp [rank, specRule])) b1 hp
              (by rw [b2.1, a2.1]; exact hml) b5.1 b5.2 as ⟨r3, s3, hpost⟩
            obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hpost
            have hF3 : (fun n => sx st (specSrc src) (specToks toks) pos.val b n termAlt) = fun n =>
                (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .term).bind
                  (tailRes (fun tr => .seq [tr])) :=
              funext (fun n => termAlt_exec st _ _ _ b n)
            have hA3 := agree_tail (k := fun tr => .seq [tr])
              (Q' := fun t hit => SumQ st (specSrc src) (specToks toks) pos.val (viewOf s3) (.alt 2 t) hit)
              (agree_of_agrees c6 (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s3) hit.value v)
                (fun v _ h => ⟨v, rfl, h⟩))
              (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact sum_action_term st _ _ _ _ v, hmv⟩)
            rw [← hF3] at hA3
            exact ⟨c1, a2.trans (b2.trans c2), c3, c4, IfOk.and c5 c7, round_of_agree
              (fun n => sum_round st _ _ _ _ n) (agree_next (sx_mono st _ _ _ _ _) a6
                (agree_next (sx_mono st _ _ _ _ _) b6 (agree_last hA3)))⟩

theorem sum_dispatch (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (pos x : Usize) (he : EndsEof toks) (hr : Room toks)
    (hfit : SeedsFit .sum seeds pos.val) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .term expression.parse_term x) :
    DispatchSpec st toks src seeds .Sum pos x := by
  intro s b hg hml hm hms
  unfold memo_dispatch
  exact sum_raw_step st toks src seeds b s pos x he hr hfit hg hp hml hm hms hT

theorem parse_sum_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .term expression.parse_term c) :
    RuleSpec st toks src .sum expression.parse_sum b := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold expression.parse_sum
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨x, rfl, hx⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      have hfuel : (x.val + 1) / 2 = b.val / 2 := by rw [hx]
      rw [← hfuel]
      exact left_recursive_step st toks src seeds .Sum s pos x rfl
        (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule,
          Spec.Rule.leftRecursive])
        hfit hg hp hml hm hms (sum_dispatch st toks src seeds pos x he hr hfit hp (hT x hx))
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        subst r1_post
        refine ⟨hg, Grow.refl s, trivial, trivial, trivial, ?_, trivial⟩
        simp only [resErr, Agrees, hb0, Nat.zero_div]
        exact parseRule_zero st _ _ _ _

end seedbed_python.parser
