import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.FastBinary

abbrev Ans := Spec.Res Spec.Value

def val (v : Spec.Node) (q : Nat) : Ans := .ok (.val (.node v)) q

structure Level (R N : Spec.Rule) (ops : List BinAlt) : Prop where
  body : Spec.pythonGrammar.body R =
    .choice (ops.map (fun a => binAlt R N a.op) ++ [passAlt N])
  action : ∀ src toks p q t, Spec.spineAction src toks R p q t =
    Spec.binaryRule (Spec.extra toks p q) (ops.map (·.bop)) t
  different : R ≠ N
  leader : Spec.pythonGrammar.leader N ≠ some R
  left : Spec.pythonGrammar.leftRec R = true
  lower : rank N < rank R

def Pick (k : Option token.TokenKind) (ops : List BinAlt) : Option tree.Operator → Prop
  | none => ∀ a ∈ ops, k ≠ some a.op
  | some op => ∃ front a rest, ops = front ++ a :: rest ∧
      (∀ b ∈ front, k ≠ some b.op) ∧ k = some a.op ∧ a.bop = op ∧ BinKind a.op

theorem skip (F : BinAlt → Option Ans) (front rest : List BinAlt) (last : Option Ans)
    (h : ∀ a ∈ front, F a = some .fail) (i : Nat) :
    chainTo ((front ++ rest).map F) i last = chainTo (rest.map F) (i + front.length) last := by
  induction front generalizing i with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, List.map_cons, chainTo, h a List.mem_cons_self, Option.bind_some,
      chooseNext, List.length_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Nat.add_assoc, Nat.add_comm 1]

section
variable {R N : Spec.Rule} {ops : List BinAlt}
variable (src : List Nat) (toks : List Spec.Tok) (p : Nat)

theorem pass (h : Level R N ops) (b : Ans) (n : Nat)
    (hskip : ∀ a ∈ ops, bx src toks R p b n (binAlt R N a.op) = some .fail) :
    roundOf src toks R p n b =
      (((Spec.run Spec.pythonGrammar src toks n [] p N).bind
        (tailRes (fun tr => .seq [tr]))).bind (chooseNext ops.length (some .fail))).map
          (Spec.ruleRes Spec.pythonGrammar src toks R p) := by
  rw [round_chain src toks R N p b ops h.body]
  have hx := skip (fun a => bx src toks R p b n (binAlt R N a.op)) ops []
    (bx src toks R p b n (passAlt N)) hskip 0
  simp only [List.append_nil, List.map_nil, Nat.zero_add] at hx
  rw [hx, chainTo, passAlt_exec src toks R p b N h.leader h.different]

theorem head_round (h : Level R N ops) (n : Nat) :
    roundOf src toks R p n .fail =
      (((Spec.run Spec.pythonGrammar src toks n [] p N).bind
        (tailRes (fun tr => .seq [tr]))).bind (chooseNext ops.length (some .fail))).map
          (Spec.ruleRes Spec.pythonGrammar src toks R p) :=
  pass src toks p h _ _ (fun _ _ => binAlt_fail _ _ _ _ _ _ _)

theorem stop_round (h : Level R N ops) (l : Spec.Node) (e n : Nat)
    (hstop : Pick (Spec.kindAt toks e) ops none ∨
      Spec.run Spec.pythonGrammar src toks n [] (e + 1) N = some .fail) :
    roundOf src toks R p n (val l e) = roundOf src toks R p n .fail := by
  rw [head_round src toks p h]
  apply pass src toks p h
  intro a ha
  by_cases hk : Spec.kindAt toks e = some a.op
  · rcases hstop with hs | hs
    · exact absurd hk (hs a ha)
    · unfold val
      rw [binAlt_yes src toks R p N h.leader h.different _ n e _ hk, hs]
      rfl
  · exact binAlt_no src toks R p N _ _ e _ hk

theorem rhs_round (h : Level R N ops) (l : Spec.Node) (e n : Nat) (op : tree.Operator)
    (hpick : Pick (Spec.kindAt toks e) ops (some op)) :
    ∃ i rest, (ops.map (·.bop))[i]? = some op ∧
      roundOf src toks R p n (val l e) =
        (((Spec.run Spec.pythonGrammar src toks n [] (e + 1) N).bind
          (tailRes (fun tr => .seq [.val (.node l), .tok e, tr]))).bind (chooseNext i rest)).map
            (Spec.ruleRes Spec.pythonGrammar src toks R p) := by
  obtain ⟨front, a, back, rfl, hf, hk, rfl, _⟩ := hpick
  let F : BinAlt → Option Ans := fun a => bx src toks R p (val l e) n (binAlt R N a.op)
  let last := bx src toks R p (val l e) n (passAlt N)
  refine ⟨front.length, chainTo (back.map F) (front.length + 1) last, ?_, ?_⟩
  · simp
  · have hs : ∀ a ∈ front, F a = some .fail :=
      fun b hb => binAlt_no _ _ _ _ _ _ _ _ _ (hf b hb)
    rw [round_chain _ _ _ _ _ _ _ h.body, skip F front (a :: back) last hs 0]
    simp only [Nat.zero_add, List.map_cons, chainTo]
    have ha : F a = _ := binAlt_yes src toks R p N h.leader h.different _ n e (.val (.node l)) hk
    rw [ha]

theorem head_exact (h : Level R N ops) (n : Nat) (r : Spec.Outcome Spec.Value)
    (hr : Spec.run Spec.pythonGrammar src toks n [] p N = some (resOf r))
    (hv : ∀ v q, r = .matched v q → ∃ t, v = .node t) :
    roundOf src toks R p n .fail = some (resOf r) := by
  rw [head_round src toks p h, hr]
  cases r with
  | noMatch => rfl
  | error => rfl
  | matched v q =>
    obtain ⟨t, rfl⟩ := hv _ _ rfl
    have hi : (ops.map (·.bop))[ops.length]? = none := by simp
    simp only [resOf, Option.bind_some, tailRes, chooseNext, Option.map_some, Spec.ruleRes,
      action_pass (src := src) toks R _ h.action p q _ t hi]

theorem rhs_exact (h : Level R N ops) (l r : Spec.Node) (op : tree.Operator) (e q n : Nat)
    (hpick : Pick (Spec.kindAt toks e) ops (some op))
    (hr : Spec.run Spec.pythonGrammar src toks n [] (e + 1) N = some (val r q)) :
    roundOf src toks R p n (val l e) = some (val (.binOp l op r (Spec.extra toks p q)) q) := by
  obtain ⟨i, rest, hi, hround⟩ := rhs_round src toks p h l e n op hpick
  rw [hround, hr]
  simp only [val, Option.bind_some, tailRes, chooseNext, Option.map_some, Spec.ruleRes,
    action_bin (src := src) toks R _ h.action p q e _ op l r hi]

end

abbrev Rd := Nat → Ans → Option Ans
abbrev Out := core.result.Result (Option (Hit tree.NodeId)) error.ParseError
def AgreesFrom (rd : Rd) (len f : Nat) (nodes : View) (b : Ans) (e : Nat) : Out → Prop
  | .Ok none => LoopAns rd len b e .fail
  | .Ok (some hit) => ∃ v, LoopAns rd len b e (val v hit.«end».val) ∧ Means nodes hit.value v
  | .Err (.InvalidSyntax _) => LoopAns rd len b e .error
  | .Err (.TooDeep _) => LoopNone rd f b e
  | .Err .TooLarge => nodes.Big

theorem AgreesFrom.prev {rd : Rd} {len f e q : Nat} {b : Ans} {v : Spec.Node}
    {nodes : View} {r : Out} (hm : ∀ i j x, i ≤ j → Spec.Le (rd i x) (rd j x))
    (h : Eventually (fun n => rd n b) (val v q)) (hlt : e < q) (hle : q ≤ len)
    (hnext : AgreesFrom rd len f nodes (val v q) q r) : AgreesFrom rd len f nodes b e r := by
  match r, hnext with
  | .Ok none, ha => exact loopAns_next _ h hlt hle ha
  | .Ok (some hit), ⟨t, ha, ht⟩ => exact ⟨t, loopAns_next _ h hlt hle ha, ht⟩
  | .Err (.InvalidSyntax _), ha => exact loopAns_next _ h hlt hle ha
  | .Err (.TooDeep _), ha => exact loopNone_next _ hm h hlt ha
  | .Err .TooLarge, ha => exact ha

theorem AgreesFrom.initial {src : List Nat} {toks : List Spec.Tok} {R : Spec.Rule}
    {p x : Nat} {nodes : View} {r : Out} (hl : Spec.pythonGrammar.leftRec R = true)
    (h : AgreesFrom (roundOf src toks R p) toks.length (x / 2) nodes .fail p r) :
    Agrees src toks R p ((x + 1) / 2) nodes r := by
  match r, h with
  | .Ok none, ha => exact specAns_of_loop hl ha
  | .Ok (some hit), ⟨v, ha, ht⟩ => exact ⟨v, specAns_of_loop hl ha, ht⟩
  | .Err (.InvalidSyntax _), ha => exact specAns_of_loop hl ha
  | .Err (.TooDeep _), ha => exact parseRule_none_le _ _ (by scalar_tac) (none_of_loop hl ha)
  | .Err .TooLarge, ha => exact ha

section
variable {R N : Spec.Rule} {ops : List BinAlt}
variable {src : List Nat} {toks : List Spec.Tok} {p e f len : Nat}

theorem head_agree (h : Level R N ops) {r : Out} {nodes : View}
    (ha : Agrees src toks N p f nodes r) :
    RoundAgrees (roundOf src toks R p) .fail f nodes r := by
  match r, ha with
  | .Ok none, ha =>
    obtain ⟨i, hi⟩ := ev_run ha
    exact ⟨i, fun n hn => head_exact _ _ _ h n .noMatch (hi n hn) (by intros; contradiction)⟩
  | .Ok (some hit), ⟨v, ha, hmv⟩ =>
    obtain ⟨i, hi⟩ := ev_run ha
    refine ⟨v, ⟨i, fun n hn => head_exact _ _ _ h n (.matched (.node v) hit.«end».val)
      (hi n hn) ?_⟩, hmv⟩
    intro w q he
    cases he
    exact ⟨_, rfl⟩
  | .Err (.InvalidSyntax _), ha =>
    obtain ⟨i, hi⟩ := ev_run ha
    exact ⟨i, fun n hn => head_exact _ _ _ h n .error (hi n hn) (by intros; contradiction)⟩
  | .Err (.TooDeep _), ha =>
    show roundOf src toks R p f .fail = none
    rw [head_round _ _ _ h f, run_none_of_parseRule ha]
    rfl
  | .Err .TooLarge, ha => exact ha

theorem stop (h : Level R N ops) (l : Spec.Node)
    (first : FirstHit (roundOf src toks R p) (val l e) e)
    (hs : Pick (Spec.kindAt toks e) ops none ∨ SpecAns src toks N (e + 1) .noMatch) :
    LoopAns (roundOf src toks R p) len (val l e) e (val l e) := by
  rcases first with hbad | ⟨u, q, hq, i, hi⟩
  · cases hbad
  refine loopAns_stop _ (r := .ok u q) ?_ (Nat.not_lt.mpr hq)
  rcases hs with hs | hs
  · exact ⟨i, fun n hn => (stop_round _ _ _ h l e n (.inl hs)).trans (hi n hn)⟩
  · obtain ⟨j, hj⟩ := ev_run hs
    exact ⟨max i j, fun n hn =>
      (stop_round _ _ _ h l e n (.inr (hj n (by scalar_tac)))).trans (hi n (by scalar_tac))⟩

theorem rhs_break (h : Level R N ops) (l : Spec.Node)
    {nodes : View} {err : error.ParseError} {op : tree.Operator}
    (hpick : Pick (Spec.kindAt toks e) ops (some op))
    (hr : Agrees src toks N (e + 1) f nodes (.Err err)) :
    AgreesFrom (roundOf src toks R p) len f nodes (val l e) e (.Err err) := by
  cases err with
  | InvalidSyntax _ =>
    obtain ⟨i, hi⟩ := ev_run hr
    refine loopAns_error _ ⟨i, fun n hn => ?_⟩
    obtain ⟨_, _, _, hx⟩ := rhs_round src toks p h l e n op hpick
    have hn1 := hi n hn
    dsimp only at hn1 ⊢
    rw [hx, hn1]
    rfl
  | TooDeep _ =>
    apply loopNone_here
    obtain ⟨_, _, _, hx⟩ := rhs_round src toks p h l e f op hpick
    rw [hx, run_none_of_parseRule hr]
    rfl
  | TooLarge => exact hr

theorem rhs_ok (h : Level R N ops) (l : Spec.Node) {r : Spec.Node} {q : Nat}
    {op : tree.Operator} (hpick : Pick (Spec.kindAt toks e) ops (some op))
    (hr : SpecAns src toks N (e + 1) (.matched (.node r) q)) :
    Eventually (fun n => roundOf src toks R p n (val l e))
      (val (.binOp l op r (Spec.extra toks p q)) q) := by
  obtain ⟨i, hi⟩ := ev_run hr
  exact ⟨i, fun n hn => rhs_exact _ _ _ h l r op _ q n hpick (hi n hn)⟩

end

end seedbed_python.parser.FastBinary
