import Proofs.Parser.TypeAliasAlt
import Proofs.Parser.StmtBase
import Proofs.Parser.PatternsStep
import Proofs.Parser.MatchGuardStep
import Proofs.Parser.Block
import Proofs.Parser.SliceParts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem ev_soft (w : List Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk : Spec.softAt src toks p w = true)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) x) :
    Eventually (fun n => SQ st src toks n (.soft w :: rest) acc p) x := by
  simp only [SQ_soft, hk, ↓reduceIte]
  exact h

theorem sq_soft_none (w : List Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    (hk : Spec.softAt src toks p w = true)
    (h : SQ st src toks f rest (acc ++ [.tok p]) (p + 1) = none) :
    SQ st src toks f (.soft w :: rest) acc p = none := by
  simp only [SQ_soft, hk, ↓reduceIte]
  exact h

theorem ev_soft_no (w : List Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat)
    (hk : Spec.softAt src toks p w = false) :
    Eventually (fun n => SQ st src toks n (.soft w :: rest) acc p) .fail := by
  refine eventually_const (fun n => ?_)
  simp [SQ_soft, hk]

end

theorem agree_err_runL (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : AgreesL st src toks N q f' nodes (.Err e)) :
    Agree (fun n => Spec.run (Spec.grammar st) src toks n [] q N) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o => exact ev_run a
  | TooDeep o => exact run_none_of_parseRule (parseRule_none_le st _ _ hf a)
  | TooLarge => exact a

theorem agree_none_runL (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (q : Nat) (f : Nat) (nodes : View)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (a : AgreesL st src toks N q f nodes (.Ok none)) :
    Agree (fun n => Spec.run (Spec.grammar st) src toks n [] q N) f Q nodes.Big (.Ok none) :=
  ev_run a

theorem agree_err_run (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : Agrees st src toks N q f' nodes (.Err e)) :
    Agree (fun n => Spec.run (Spec.grammar st) src toks n [] q N) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o => exact ev_run a
  | TooDeep o => exact run_none_of_parseRule (parseRule_none_le st _ _ hf a)
  | TooLarge => exact a

theorem agree_none_run (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (q : Nat) (f : Nat) (nodes : View)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (a : Agrees st src toks N q f nodes (.Ok none)) :
    Agree (fun n => Spec.run (Spec.grammar st) src toks n [] q N) f Q nodes.Big (.Ok none) :=
  ev_run a

theorem olc_err_agrees (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref N) :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact optref_error_ev st _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact optref_none st _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a

theorem soft_next_lt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (he : EndsEof toks) (p : Nat)
    (w : List Nat) (h : Spec.softAt (specSrc src) (specToks toks) p w = true) :
    p + 1 < toks.val.length := by
  unfold Spec.softAt at h
  cases hq : (specToks toks)[p]? with
  | none => simp [hq] at h
  | some t =>
    simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [specToks, List.getElem?_map] using hq)
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨h0, hl⟩ := he
    by_contra hc
    have hp : p = toks.val.length - 1 := by scalar_tac
    have hk : a.kind = .Name := by simpa [specTok] using h.1.1.1
    have hk' : (toks.val[p]).kind = .Name := by rw [hget]; exact hk
    subst hp
    rw [hl] at hk'
    cases hk'

theorem match_case_means (l : View) (id pat : tree.NodeId) (gd : Option tree.NodeId)
    (bl : tree.NodeList) (range : text.TextRange) (pv : Spec.Node) (gv : Option Spec.Node)
    (bs : List Spec.Node) (bids : List tree.NodeId) (k : Nat)
    (hid : id.val = l.nodes.length) (hp : meaning l k pat = some pv)
    (hg : gd.mapM (meaning l k) = some gv)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids)
    (hb : bids.mapM (meaning l k) = some bs) :
    Means (l.push ⟨.MatchCase ⟨pat, gd, bl⟩, range⟩) id (.matchCase pv gv bs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.MatchCase ⟨pat, gd, bl⟩, range⟩
  have hp' : meaning ⟨l.nodes ++ [⟨.MatchCase ⟨pat, gd, bl⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k pat =
      some pv := meaning_le hsub k pat pv hp
  have hg' : gd.mapM (meaning ⟨l.nodes ++ [⟨.MatchCase ⟨pat, gd, bl⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) =
      some gv := optionMapM_le (fun a => meaning_le hsub k a) gd gv hg
  have hb' : bids.mapM (meaning ⟨l.nodes ++ [⟨.MatchCase ⟨pat, gd, bl⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) =
      some bs := listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsb, Option.bind_some, hp', hg', hb']
  rfl

end seedbed_python.parser
