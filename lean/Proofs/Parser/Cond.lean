import Proofs.Parser.Power
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (src : List Nat) (toks : List Spec.Tok)

def SQ (n : Nat) (items : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    Option (Spec.Res Spec.Value) :=
  Spec.execSeq src toks (Spec.run Spec.pythonGrammar src toks n []) [] items false acc p

def kont (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => SQ src toks n rest (acc ++ [t]) q
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem SQ_ref (n : Nat) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ src toks n (.ref N :: rest) acc p =
      (Spec.run Spec.pythonGrammar src toks n [] p N).bind (kont src toks n rest acc) := by
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor]
  congr 1
  funext res
  cases res <;> simp [kont, SQ, Spec.Peg.isCut]

theorem SQ_tok (n : Nat) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ src toks n (.tok k :: rest) acc p =
      if Spec.kindAt toks p = some k then SQ src toks n rest (acc ++ [.tok p]) (p + 1)
      else some .fail := by
  simp only [SQ, Spec.execSeq, Spec.exec]
  split <;> simp [Spec.Peg.isCut]

theorem SQ_nil (n : Nat) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ src toks n [] acc p = some (.ok (.seq acc) p) := rfl

theorem cx_seq (p n : Nat) (items : List (Spec.Peg Spec.Rule)) :
    cx src toks p n (.seq items) = SQ src toks n items [] p := rfl

end

def condAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .disjunction, .tok .KwIf, .ref .disjunction, .tok .KwElse, .ref .expression]

theorem ifexp_means (l : View) (id test body orelse : tree.NodeId) (range : text.TextRange)
    (tv bv ov : Spec.Node) (hid : id.val = l.nodes.length) (h1 : Means l test tv) (h2 : Means l body bv)
    (h3 : Means l orelse ov) :
    Means (l.push ⟨.Expr (.IfExp test body orelse), range⟩) id (.ifExp tv bv ov (specSpan range)) := by
  obtain ⟨k1, e1⟩ := h1
  obtain ⟨k2, e2⟩ := h2
  obtain ⟨k3, e3⟩ := h3
  refine ⟨max (max k1 k2) k3 + 1, ?_⟩
  have m1 : meaning ⟨l.nodes ++ [⟨.Expr (.IfExp test body orelse), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max (max k1 k2) k3) test = some tv :=
    meaning_le_gen (View.Sub.push l ⟨.Expr (.IfExp test body orelse), range⟩) k1 _
      (Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_left _ k3)) test tv e1
  have m2 : meaning ⟨l.nodes ++ [⟨.Expr (.IfExp test body orelse), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max (max k1 k2) k3) body = some bv :=
    meaning_le_gen (View.Sub.push l ⟨.Expr (.IfExp test body orelse), range⟩) k2 _
      (Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_left _ k3)) body bv e2
  have m3 : meaning ⟨l.nodes ++ [⟨.Expr (.IfExp test body orelse), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max (max k1 k2) k3) orelse = some ov :=
    meaning_le_gen (View.Sub.push l ⟨.Expr (.IfExp test body orelse), range⟩) k3 _
      (Nat.le_max_right _ _) orelse ov e3
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, m1, m2, m3]
  rfl

theorem conditional_body_eq : expression.conditional_body = viaDescend expression.disjunction_raw := by
  funext src s pos x
  unfold expression.conditional_body viaDescend
  rfl

def condBody : RuleFn := fun src s pos val => do
  let (r1, state1) ← expression.conditional_body src s pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
    | some body =>
      let b ← parser.«at» state1 body.«end» token.TokenKind.KwIf
      if b
      then
        let i ← body.«end» + 1#usize
        let (r2, state2) ← expression.parse_disjunction src state1 i val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | none =>
            ok (core.result.Result.Ok val1, state2)
          | some test =>
            let b1 ← parser.«at» state2 test.«end» token.TokenKind.KwElse
            if b1
            then
              let i1 ← test.«end» + 1#usize
              let (r3, state3) ← expression.parse_expression src state2 i1 val
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                match val3 with
                | none =>
                  ok (core.result.Result.Ok val1, state3)
                | some orelse =>
                  action.finish state3 (tree.NodeKind.Expr
                    (tree.Expr.IfExp test.value body.value orelse.value)) pos orelse.«end»
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
                ok (r4, state3)
            else
              ok (core.result.Result.Ok val1, state2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
      else
        ok (core.result.Result.Ok val1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem conditional_eq : expression.conditional = viaDescend condBody := by
  funext src s pos x
  unfold expression.conditional viaDescend condBody
  rfl

theorem agree_exit {Fa : Nat → Option (Spec.Res Spec.Value)}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hKf : ∀ n, K n .fail = some .fail) (hKe : ∀ n, K n .error = some .error)
    (h : Agree Fa f Q' L r) (hn : ∀ hit, r ≠ .Ok (some hit)) :
    Agree (fun n => (Fa n).bind (K n)) f Q L r := by
  match r, h with
  | .Ok none, h => exact eventually_bind h (eventually_const (fun n => hKf n))
  | .Ok (some hit), _ => exact absurd rfl (hn hit)
  | .Err (.InvalidSyntax _), h => exact eventually_bind h (eventually_const (fun n => hKe n))
  | .Err (.TooDeep _), h =>
    show (Fa f).bind (K f) = none
    rw [show Fa f = none from h]
    rfl
  | .Err .TooLarge, h => exact h

section
variable (src : List Nat) (toks : List Spec.Tok)

theorem lift_ref_tok (N : Spec.Rule) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p N) (.ok t q))
    (hk : Spec.kindAt toks q = some k)
    (h : Agree (fun n => SQ src toks n rest (acc ++ [t, .tok q]) (q + 1)) f Q L r) :
    Agree (fun n => SQ src toks n (.ref N :: .tok k :: rest) acc p) f Q L r := by
  simp only [SQ_ref]
  refine agree_bind (mono_run src toks p N) hev ?_
  have e : (fun n => kont src toks n (.tok k :: rest) acc (.ok t q)) =
      fun n => SQ src toks n rest (acc ++ [t, .tok q]) (q + 1) :=
    funext fun n => by simp [kont, SQ_tok, hk]
  rw [e]
  exact h

theorem lift_ref_tok_ev (N : Spec.Rule) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value)
    {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p N) (.ok t q))
    (hk : Spec.kindAt toks q = some k)
    (h : Eventually (fun n => SQ src toks n rest (acc ++ [t, .tok q]) (q + 1)) x) :
    Eventually (fun n => SQ src toks n (.ref N :: .tok k :: rest) acc p) x := by
  simp only [SQ_ref]
  have e : (fun n => kont src toks n (.tok k :: rest) acc (.ok t q)) =
      fun n => SQ src toks n rest (acc ++ [t, .tok q]) (q + 1) :=
    funext fun n => by simp [kont, SQ_tok, hk]
  exact eventually_bind hev (by rw [e]; exact h)

theorem lift_ref_no (N : Spec.Rule) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value)
    (hev : Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p N) (.ok t q))
    (hk : Spec.kindAt toks q ≠ some k) :
    Eventually (fun n => SQ src toks n (.ref N :: .tok k :: rest) acc p) .fail := by
  simp only [SQ_ref]
  exact eventually_bind hev (eventually_const (fun n => by simp [kont, SQ_tok, hk]))

theorem exit_ref {N : Spec.Rule} (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p f : Nat) {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agree (fun n => Spec.run Spec.pythonGrammar src toks n [] p N) f Q' L r)
    (hn : ∀ hit, r ≠ .Ok (some hit)) :
    Agree (fun n => SQ src toks n (.ref N :: rest) acc p) f Q L r := by
  simp only [SQ_ref]
  exact agree_exit (fun _ => rfl) (fun _ => rfl) h hn

end

end seedbed_python.parser
