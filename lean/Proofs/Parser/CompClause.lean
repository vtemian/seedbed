import Proofs.Parser.CompIfLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ifsStar : Spec.Peg Spec.Rule := .star (preAlt .KwIf .disjunction)

def clauseTail : List (Spec.Peg Spec.Rule) := [.tok .KwIn, .cut, .ref .disjunction, ifsStar]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

def SQC (n : Nat) (items : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    Option (Spec.Res Spec.Value) :=
  Spec.execSeq src toks (Spec.run (Spec.grammar st) src toks n []) [] items true acc p

def SQx (i n : Nat) (items : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    Option (Spec.Res Spec.Value) :=
  (SQ st src toks n items acc p).bind (chooseNext i (some .fail))

def SQCx (i n : Nat) (items : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    Option (Spec.Res Spec.Value) :=
  (SQC st src toks n items acc p).bind (chooseNext i (some .fail))

def kx (i n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => SQx st src toks i n rest (acc ++ [t]) q
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

def kxC (i n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => SQCx st src toks i n rest (acc ++ [t]) q
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem SQx_ref (i n : Nat) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQx st src toks i n (.ref N :: rest) acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (kx st src toks i n rest acc) := by
  unfold SQx
  rw [SQ_ref, Option.bind_assoc]
  congr 1
  funext res
  cases res <;> simp [kont, kx, SQx, chooseNext]

theorem SQx_tok (i n : Nat) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQx st src toks i n (.tok k :: rest) acc p =
      if Spec.kindAt toks p = some k then SQx st src toks i n rest (acc ++ [.tok p]) (p + 1)
      else some .fail := by
  unfold SQx
  rw [SQ_tok]
  split
  · rfl
  · simp [chooseNext]

theorem SQx_cut (i n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQx st src toks i n (.cut :: rest) acc p = SQCx st src toks i n rest (acc ++ [.empty]) p := by
  simp only [SQx, SQ, SQCx, SQC, Spec.execSeq, Spec.exec, Option.bind_some, Spec.Peg.isCut]
  rfl

theorem SQCx_ref (i n : Nat) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQCx st src toks i n (.ref N :: rest) acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (kxC st src toks i n rest acc) := by
  simp only [SQCx, SQC, Spec.execSeq, Spec.exec, Spec.seedFor, Option.bind_assoc]
  congr 1
  funext res
  cases res <;> simp [kxC, SQCx, SQC, chooseNext, Spec.Peg.isCut]

theorem SQCx_star (i n : Nat) (len : Nat) (hl : toks.length = len) (acc : List (Spec.PTree Spec.Value)) (p : Nat)
    (stp : Nat → Option (Spec.Res Spec.Value))
    (hs : ∀ q, stp q = Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] (preAlt .KwIf .disjunction) q) :
    SQCx st src toks i n [ifsStar] acc p =
      (Spec.iterate stp (len + 1) p []).bind (fun
        | .ok t q => some (.ok (.alt i (.seq (acc ++ [t]))) q)
        | .error => some .error
        | .fail => some .fail
        | .cutFail => some .fail) := by
  have hf : stp = fun q => Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] (preAlt .KwIf .disjunction) q :=
    funext hs
  subst hf
  simp only [SQCx, SQC, Spec.execSeq, Spec.exec, ifsStar, hl, Option.bind_assoc]
  congr 1
  funext res
  cases res <;> simp [chooseNext]

end

theorem ok_pred_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem cc_ok (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule) (p q f : Nat) (v : Spec.Node)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks N p (.matched (.node v) q))
    (h : Agree (fun n => K n (.ok (.val (.node v)) q)) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind (K n)) f Q L r :=
  agree_bind (mono_run st _ _ p N) (ev_run hsa) (by simpa only [resOf] using h)

theorem cc_ev (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule) (p q : Nat) (v : Spec.Node)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) {x : Spec.Res Spec.Value}
    (hsa : SpecAns st src toks N p (.matched (.node v) q))
    (h : Eventually (fun n => K n (.ok (.val (.node v)) q)) x) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind (K n)) x :=
  eventually_bind (ev_run hsa) (by simpa only [resOf] using h)

theorem cc_none (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule) (p : Nat)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (hKf : ∀ n, K n .fail = some .fail)
    (a : SpecAns st src toks N p .noMatch) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind (K n)) .fail :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simp [resOf, hKf n]))

theorem cc_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (hKe : ∀ n, K n .error = some .error)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind (K n)) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [resOf, hKe n]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

section
variable (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)

theorem star_ev (i : Nat) (acc : List (Spec.PTree Spec.Value)) (q e : Nat) (L : List (Spec.PTree Spec.Value))
    (h : IterAns (StepF st src toks .KwIf .disjunction) toks.val.length [] q (.ok (.list L) e)) :
    Eventually (fun n => SQCx st (specSrc src) (specToks toks) i n [ifsStar] acc q)
      (.ok (.alt i (.seq (acc ++ [.list L]))) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  beta_reduce
  rw [SQCx_star st _ _ i n _ hl acc q _ (fun _ => rfl)]
  have h1 := hn n (toks.val.length + 1) hn' (by scalar_tac)
  show (Spec.iterate (StepF st src toks .KwIf .disjunction n) _ q []).bind _ = _
  rw [h1]
  rfl

theorem star_error (i : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepF st src toks .KwIf .disjunction) toks.val.length [] q .error) :
    Eventually (fun n => SQCx st (specSrc src) (specToks toks) i n [ifsStar] acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  beta_reduce
  rw [SQCx_star st _ _ i n _ hl acc q _ (fun _ => rfl)]
  have h1 := hn n (toks.val.length + 1) hn' (by scalar_tac)
  show (Spec.iterate (StepF st src toks .KwIf .disjunction n) _ q []).bind _ = _
  rw [h1]
  rfl

theorem star_none (i : Nat) (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepF st src toks .KwIf .disjunction) f [] q) :
    SQCx st (specSrc src) (specToks toks) i f [ifsStar] acc q = none := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  rw [SQCx_star st _ _ i f _ hl acc q _ (fun _ => rfl)]
  have h1 := h (toks.val.length + 1)
  show (Spec.iterate (StepF st src toks .KwIf .disjunction f) _ q []).bind _ = _
  rw [h1]
  rfl

end

theorem compr_means (l : View) (id tt ii : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (a : U32) (t i : Spec.Node) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (ht : meaning l k tt = some t) (hi : meaning l k ii = some i) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩) id (.comprehension t i vs a.val (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vs :=
    listMapM_le (fun a' => meaning_le (View.Sub.push l ⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩) k a') ids vs hm
  have ht' : meaning ⟨l.nodes ++ [⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k tt = some t :=
    meaning_le (View.Sub.push l ⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩) k tt t ht
  have hi' : meaning ⟨l.nodes ++ [⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k ii = some i :=
    meaning_le (View.Sub.push l ⟨.Comprehension ⟨tt, ii, nl, a⟩, range⟩) k ii i hi
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', ht', hi']
  rfl

end seedbed_python.parser
