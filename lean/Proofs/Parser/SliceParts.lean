import Proofs.Parser.TupleRule
import Proofs.Parser.StarNamedExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def OMeans (nodes : View) (o : Option tree.NodeId) (n : Option Spec.Node) : Prop :=
  match o, n with
  | none, none => True
  | some id, some v => Means nodes id v
  | _, _ => False

theorem OMeans.mapM {l l' : View} {o : Option tree.NodeId} {n : Option Spec.Node} (h : OMeans l o n)
    (hs : l.Sub l') : ∃ K, ∀ K', K ≤ K' → o.mapM (meaning l' K') = some n := by
  cases o with
  | none =>
    cases n with
    | none => exact ⟨0, fun _ _ => rfl⟩
    | some v => exact absurd h (by simp [OMeans])
  | some id =>
    cases n with
    | none => exact absurd h (by simp [OMeans])
    | some v =>
      obtain ⟨k, hk⟩ := h
      refine ⟨k, fun K' hK' => ?_⟩
      have h1 := meaning_le_gen hs k K' hK' _ _ hk
      simp only [Option.mapM, h1]
      rfl

theorem OMeans.grow {l l' : View} {o : Option tree.NodeId} {n : Option Spec.Node} (h : OMeans l o n)
    (hs : l.Sub l') : OMeans l' o n := by
  cases o with
  | none =>
    cases n with
    | none => trivial
    | some v => exact absurd h (by simp [OMeans])
  | some id =>
    cases n with
    | none => exact absurd h (by simp [OMeans])
    | some v => exact Means.grow h hs

theorem slice_node_means (l : View) (id : tree.NodeId) (lo up st : Option tree.NodeId)
    (range : text.TextRange) (n1 n2 n3 : Option Spec.Node) (hid : id.val = l.nodes.length)
    (h1 : OMeans l lo n1) (h2 : OMeans l up n2) (h3 : OMeans l st n3) :
    Means (l.push ⟨.Expr (.Slice lo up st), range⟩) id (.slice n1 n2 n3 (specSpan range)) := by
  have hs := View.Sub.push l ⟨.Expr (.Slice lo up st), range⟩
  obtain ⟨K1, k1⟩ := h1.mapM hs
  obtain ⟨K2, k2⟩ := h2.mapM hs
  obtain ⟨K3, k3⟩ := h3.mapM hs
  refine ⟨max K1 (max K2 K3) + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  have a1 := k1 (max K1 (max K2 K3)) (Nat.le_max_left _ _)
  have a2 := k2 (max K1 (max K2 K3)) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have a3 := k3 (max K1 (max K2 K3)) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  simp only [View.push] at a1 a2 a3
  simp only [a1, a2, a3]
  rfl

theorem optNode_opt (ni : Option Spec.Node) : Spec.optNode (.opt (ni.map (fun v => .val (.node v)))) = ni := by
  cases ni <;> rfl

def OEOk (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (nodes : View) (pos : Nat)
    (o : Option tree.NodeId) (e : Usize) (ni : Option Spec.Node) : Prop :=
  OMeans nodes o ni ∧
    match ni with
    | none => e.val = pos ∧ SpecAns st (specSrc src) (specToks toks) .expression pos .noMatch
    | some v => SpecAns st (specSrc src) (specToks toks) .expression pos (.matched (.node v) e.val) ∧
        pos < e.val ∧ e.val ≤ toks.val.length ∧ SolidEnd toks e.val

def OEAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos f : Nat)
    (nodes : View) :
    core.result.Result (Option tree.NodeId × Usize) error.ParseError → Prop
  | .Ok (o, e) => ∃ ni, OEOk st toks src nodes pos o e ni
  | .Err err => Agrees st (specSrc src) (specToks toks) .expression pos f nodes (.Err err)

theorem optional_expression_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (seeds : Seeds) (s : Parser) (pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .expression seeds pos.val) (hg : Good toks s) (hq : pos.val < toks.val.length)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    display.optional_expression src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧ OEAgree st toks src pos.val f (viewOf s') r ⦄ := by
  unfold display.optional_expression
  step with hE seeds s pos he hfit hg hq hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      exact ⟨g1, g2, trivial, agrees_fuel_le st _ _ _ _ _ hf _ g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨g1, g2, ⟨g5, g7⟩, none, trivial, rfl, g6⟩
    | some hit =>
      simp only [WP.spec_ok]
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨h1, h2, h3⟩ := g3
      have hpl : pos.val ≤ (specToks toks).length := by
        simp only [specToks, List.length_map]
        exact Nat.le_of_lt hq
      exact ⟨g1, g2, ⟨g5, g7⟩, some v, hmv, hsa, specAns_adv st _ _ .expression pos.val _ _ rfl hpl hsa, h2, g4⟩


theorem oe_lift (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (nodes : View) (pos : Nat) (o : Option tree.NodeId) (e : Usize) (ni : Option Spec.Node)
    (h : OEOk st toks src nodes pos o e ni) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hx : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest
      (acc ++ [.opt (ni.map (fun v => .val (.node v)))]) e.val) x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref .expression) :: rest) acc pos) x := by
  obtain ⟨-, h2⟩ := h
  cases ni with
  | none =>
    obtain ⟨he, hsa⟩ := h2
    rw [he] at hx
    exact opt_ref_fail st _ _ .expression rest acc pos (ev_run hsa) hx
  | some v =>
    exact opt_ref_ok st _ _ .expression rest acc pos e.val (.val (.node v)) (ev_run h2.1) hx

theorem agree_oe (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (nodes : View) (pos : Nat) (o : Option tree.NodeId) (e : Usize) (ni : Option Spec.Node)
    (h : OEOk st toks src nodes pos o e ni) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hx : Agree (fun n => SQ st (specSrc src) (specToks toks) n rest
      (acc ++ [.opt (ni.map (fun v => .val (.node v)))]) e.val) f Q L r) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref .expression) :: rest) acc pos) f Q L r := by
  obtain ⟨-, h2⟩ := h
  have hF : (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref .expression) :: rest) acc pos) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos .expression).bind
        (optRefK st (specSrc src) (specToks toks) n rest acc pos) :=
    funext (fun n => sq_opt_ref_file st _ _ n .expression rest acc pos)
  rw [hF]
  cases ni with
  | none =>
    obtain ⟨he, hsa⟩ := h2
    rw [he] at hx
    exact agree_bind (mono_run st _ _ pos .expression) (a := .fail) (ev_run hsa) hx
  | some v =>
    exact agree_bind (mono_run st _ _ pos .expression) (a := .ok (.val (.node v)) e.val) (ev_run h2.1) hx

theorem agree_oe_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (nodes : View) (pos f f' : Nat) (hf : f ≤ f') (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (err : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) .expression pos f' nodes (.Err err)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref .expression) :: rest) acc pos) f Q
      nodes.Big (.Err err) := by
  cases err with
  | InvalidSyntax o => exact opt_ref_error st _ _ .expression rest acc pos (ev_run a)
  | TooDeep o =>
    exact opt_ref_none st _ _ .expression rest acc pos f
      (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a

end seedbed_python.parser
