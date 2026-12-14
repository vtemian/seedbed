import Proofs.Parser.AugassignSpec
import Proofs.Parser.CompClause
import Proofs.Parser.Raise
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev StepOut := Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser)

def refK (fN : RuleFn) (src : Slice U8) (s : Parser) (p x : Usize)
    (tail : Hit tree.NodeId → Parser → StepOut) : StepOut := do
  let (r, s1) ← fN src s p x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit => tail hit s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem refK_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos p x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (he : EndsEof toks) (hpl : p.val < toks.val.length) (hfit : SeedsFit N seeds p.val)
    (hN : RuleSpec st toks src N fN x)
    (G : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (hGf : ∀ n, G n .fail = some .fail) (hGe : ∀ n, G n .error = some .error)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (tail : Hit tree.NodeId → Parser → StepOut)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hT : ∀ (s1 : Parser) (hit : Hit tree.NodeId) (tv : Spec.Node), Grow s s1 → Good toks s1 →
      s1.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Means (viewOf s1) hit.value tv →
      HitOk toks p s1 (.Ok (some hit)) → Solid toks (.Ok (some hit)) →
      tail hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => G n (.ok (.val (.node tv)) hit.«end».val)) f Q s1 r s' ⦄) :
    refK fN src s p x tail ⦃ r s' => AltPost st toks src seeds pos
      (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p.val N).bind (G n)) f Q
      s r s' ⦄ := by
  unfold refK
  step with hN seeds s p he hfit hg hpl hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      exact cc_err st toks src N p.val f (x.val / 2) hf (viewOf s1) G hGe
        (Q := Q (viewOf s1)) err g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, cc_none st _ _ _ _ G hGf g6⟩
    | some hit =>
      simp only []
      obtain ⟨tv, hsa, hmv⟩ := g6
      have hTail := hT s1 hit tv g2 g1 (by rw [g2.1]; exact hml) g5 g7 hmv g3 g4
      refine WP.spec_mono hTail ?_
      rintro ⟨r, s2⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, g2.trans a2, a3, a4, a5, cc_ok st _ _ N p.val hit.«end».val f tv G hsa a6⟩

theorem altK_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (g : RuleFn) (pos p x : Usize) (f : Nat)
    (Fa : Nat → Option (Spec.Res Spec.Value)) (hmono : Mono Fa)
    (Q0 : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (hAlt : AltSpec st toks src seeds p g x Fa f Q0)
    (G : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (hGf : ∀ n, G n .fail = some .fail) (hGe : ∀ n, G n .error = some .error)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (tail : Hit tree.NodeId → Parser → StepOut)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hT : ∀ (s1 : Parser) (hit : Hit tree.NodeId) (t : Spec.PTree Spec.Value), Grow s s1 → Good toks s1 →
      s1.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Q0 (viewOf s1) t hit →
      HitOk toks p s1 (.Ok (some hit)) → Solid toks (.Ok (some hit)) →
      tail hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => G n (.ok t hit.«end».val)) f Q s1 r s' ⦄) :
    refK g src s p x tail ⦃ r s' => AltPost st toks src seeds pos
      (fun n => (Fa n).bind (G n)) f Q s r s' ⦄ := by
  unfold refK
  step with hAlt s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, trivial, trivial, agree_exit hGf hGe g6 (by simp)⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, g5, agree_exit hGf hGe g6 (by simp)⟩
    | some hit =>
      simp only []
      obtain ⟨t, hev, hq⟩ := g6
      have hTail := hT s1 hit t g2 g1 (by rw [g2.1]; exact hml) g5.1 g5.2 hq g3 g4
      refine WP.spec_mono hTail ?_
      rintro ⟨r, s2⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, g2.trans a2, a3, a4, a5, agree_bind hmono hev a6⟩

def mapAnn (q : Usize) : core.result.Result (Option (Hit tree.NodeId)) error.ParseError →
    core.result.Result (Option tree.NodeId × Usize) error.ParseError
  | .Ok none => .Ok (none, q)
  | .Ok (some hit) => .Ok (some hit.value, hit.«end»)
  | .Err e => .Err e

theorem annotation_value_eq (src : Slice U8) (s : Parser) (q x : Usize) (hq1 : q.val + 1 ≤ Usize.max) :
    statement.annotation_value src s q x = (do
      let (r, s1) ← tokThen token.TokenKind.Equal statement.parse_annotated_rhs src s q x
      ok (mapAnn q r, s1)) := by
  rw [statement.annotation_value]
  unfold tokThen
  obtain ⟨b, hb⟩ := ok_exists_of_spec (at_kind_spec s q token.TokenKind.Equal
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]))
  rw [hb]
  cases b
  · simp [no_match, mapAnn]
  · simp only [bind_ok, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, q + 1#usize = ok i :=
      ok_exists_of_spec (m := q + 1#usize) (p := fun _ => True) (by step*)
    rw [hi]
    simp only [bind_ok]
    congr 1
    funext ⟨r, s1⟩
    cases r with
    | Ok v =>
      cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch, mapAnn]
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, mapAnn]

def AnnPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (q : Usize) (f : Nat) (acc : List (Spec.PTree Spec.Value)) (s' : Parser) :
    core.result.Result (Option tree.NodeId × Usize) error.ParseError → Prop
  | .Ok (vo, e) => q.val ≤ e.val ∧ e.val ≤ toks.val.length ∧ (e = q ∨ SolidEnd toks e.val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ o k, vo.mapM (meaning (viewOf s') k) = some o ∧
        Eventually (fun n => SQ st (specSrc src) (specToks toks) n
          [.opt (preAlt token.TokenKind.Equal Spec.Rule.annotated_rhs)] acc q.val)
          (.ok (.seq (acc ++ [.opt (o.map (fun c => .seq [.tok q.val, .val (.node c)]))])) e.val)
  | .Err (.InvalidSyntax _) =>
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n
        [.opt (preAlt token.TokenKind.Equal Spec.Rule.annotated_rhs)] acc q.val) .error
  | .Err (.TooDeep _) =>
      SQ st (specSrc src) (specToks toks) f
        [.opt (preAlt token.TokenKind.Equal Spec.Rule.annotated_rhs)] acc q.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem annotation_value_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (x q : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hql : q.val ≤ toks.val.length) (hfit : SeedsFit Spec.Rule.annotated_rhs seeds (q.val + 1))
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs x)
    (acc : List (Spec.PTree Spec.Value)) (s : Parser) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    statement.annotation_value src s q x ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      AnnPost st toks src seeds q f acc s' r ⦄ := by
  rw [annotation_value_eq src s q x (by have := hr.2; scalar_tac)]
  have hI := tok_then_alt st toks src seeds token.TokenKind.Equal Spec.Rule.annotated_rhs
    statement.parse_annotated_rhs q x f (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    (by simp) he hf hfit hA
  step with hI s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  refine ⟨a1, a2, ?_⟩
  cases r1 with
  | Ok v =>
    cases v with
    | none =>
      simp only [mapAnn, AnnPost]
      exact ⟨Nat.le_refl _, hql, Or.inl trivial, a5.1, a5.2, none, 0, rfl,
        opt_fail st _ _ token.TokenKind.Equal Spec.Rule.annotated_rhs acc q.val a6⟩
    | some hit =>
      obtain ⟨t, hev, v, htv, hmv⟩ := a6
      subst htv
      obtain ⟨h1', h2', h3'⟩ := a3
      obtain ⟨k, hk⟩ := hmv
      simp only [mapAnn, AnnPost]
      exact ⟨h1', h2', Or.inr a4, a5.1, a5.2, some v, k, by simp [hk],
        opt_hit st _ _ token.TokenKind.Equal Spec.Rule.annotated_rhs acc q.val hit.«end».val _ hev⟩
  | Err e =>
    cases e with
    | InvalidSyntax o =>
      exact opt_error st _ _ token.TokenKind.Equal Spec.Rule.annotated_rhs acc q.val a6
    | TooDeep o =>
      exact opt_none st _ _ token.TokenKind.Equal Spec.Rule.annotated_rhs acc q.val f a6
    | TooLarge => exact a6

theorem annassign_means (l : View) (id tid aid : tree.NodeId) (vo : Option tree.NodeId) (simple : U32)
    (range : text.TextRange) (tv av : Spec.Node) (o : Option Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (h1 : meaning l k tid = some tv) (h2 : meaning l k aid = some av)
    (h3 : vo.mapM (meaning l k) = some o) :
    Means (l.push ⟨.Stmt (.AnnAssign tid aid vo simple), range⟩) id
      (.annAssign tv av o simple.val (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hp := View.Sub.push l ⟨.Stmt (.AnnAssign tid aid vo simple), range⟩
  have h1' := meaning_le hp k tid tv h1
  have h2' := meaning_le hp k aid av h2
  have h3' : vo.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.AnnAssign tid aid vo simple), range⟩], l.lists, l.ops,
      l.olists, l.ids⟩ k) = some o :=
    optionMapM_le (fun a => meaning_le hp k a) vo o h3
  simp only [View.push] at h1' h2'
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h1', h2', h3']
  rfl

theorem annassign_name_means (l : View) (id tid aid : tree.NodeId) (vo : Option tree.NodeId)
    (trange range : text.TextRange) (av : Spec.Node) (o : Option Spec.Node) (k : Nat)
    (htid : tid.val = l.nodes.length) (hid : id.val = l.nodes.length + 1)
    (h2 : meaning l k aid = some av) (h3 : vo.mapM (meaning l k) = some o) :
    Means ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩) id
      (.annAssign (.name .Store (specSpan trange)) av o 1 (specSpan range)) := by
  refine ⟨k + 2, ?_⟩
  have hp := (View.Sub.push l ⟨.Expr (.Name trange .Store), trange⟩).trans
    (View.Sub.push _ ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩)
  have h2' := meaning_le_gen hp k (k + 1) (Nat.le_succ k) aid av h2
  have h3' : vo.mapM (meaning ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩) (k + 1)) = some o :=
    optionMapM_le (fun a => meaning_le_gen hp k (k + 1) (Nat.le_succ k) a) vo o h3
  have e1 : ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩).nodes[l.nodes.length + 1]? =
      some ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩ := by simp [View.push]
  have e2 : ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩).nodes[l.nodes.length]? =
      some ⟨.Expr (.Name trange .Store), trange⟩ := by simp [View.push]
  have ht' : meaning ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Stmt (.AnnAssign tid aid vo 1#u32), range⟩) (k + 1) tid = some (.name .Store (specSpan trange)) := by
    unfold meaning
    simp only [htid, e2]
  unfold meaning
  simp only [hid, e1, ht', h2', h3']
  rfl

theorem augassign_means (l : View) (id tid vid : tree.NodeId) (op : tree.Operator)
    (range : text.TextRange) (tv vv : Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (h1 : meaning l k tid = some tv) (h2 : meaning l k vid = some vv) :
    Means (l.push ⟨.Stmt (.AugAssign tid op vid), range⟩) id (.augAssign tv op vv (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hp := View.Sub.push l ⟨.Stmt (.AugAssign tid op vid), range⟩
  have h1' := meaning_le hp k tid tv h1
  have h2' := meaning_le hp k vid vv h2
  simp only [View.push] at h1' h2'
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h1', h2']
  rfl

theorem assign_means (l : View) (id vid : tree.NodeId) (nl : tree.NodeList) (ids : List tree.NodeId)
    (tc : Option tree.Literal) (range : text.TextRange) (vs : List Spec.Node) (vv : Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) (h2 : meaning l k vid = some vv) :
    Means (l.push ⟨.Stmt (.Assign nl vid tc), range⟩) id (.assign vs vv (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hp := View.Sub.push l ⟨.Stmt (.Assign nl vid tc), range⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Assign nl vid tc), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vs :=
    listMapM_le (fun a' => meaning_le hp k a') ids vs hm
  have h2' := meaning_le hp k vid vv h2
  simp only [View.push] at h2'
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', h2']
  rfl

abbrev annOpt : Spec.Peg Spec.Rule := .opt (preAlt token.TokenKind.Equal Spec.Rule.annotated_rhs)

abbrev annAlt0 : Spec.Peg Spec.Rule :=
  .seq [.tok .Name, .tok .Colon, .ref .expression, annOpt]

abbrev annTarget : Spec.Peg Spec.Rule :=
  .choice [.seq [.tok .Lpar, .ref .single_target, .tok .Rpar], .ref .single_subscript_attribute_target]

abbrev annAlt1 : Spec.Peg Spec.Rule := .seq [annTarget, .tok .Colon, .ref .expression, annOpt]

abbrev assignItem : Spec.Peg Spec.Rule := .seq [.ref .star_targets, .tok .Equal]

abbrev annAlt2 : Spec.Peg Spec.Rule :=
  .seq [.plus assignItem, .ref .annotated_rhs, .notAhead (.tok .Equal), .opt Spec.Peg.never]

abbrev annAlt3 : Spec.Peg Spec.Rule := .seq [.ref .single_target, .ref .augassign, .cut, .ref .annotated_rhs]

theorem assignment_body (st : Spec.Stubs) : (Spec.grammar st).body .assignment =
    .choice ([annAlt0, annAlt1, annAlt2] ++ [annAlt3]) := rfl

theorem assignment_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .assignment = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem assignment_act0 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q i j u : Nat)
    (b : Spec.Node) (o : Option Spec.Node) :
    (Spec.grammar st).action src toks .assignment p q
      (.alt 0 (.seq [.tok i, .tok j, .val (.node b), .opt (o.map (fun c => .seq [.tok u, .val (.node c)]))])) =
      .node (.annAssign (.name .Store (Spec.tokSpan toks i)) b o 1 (Spec.extra toks p q)) := by
  cases o <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.assignmentAction,
      Spec.annotationValue]

theorem assignment_act1 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q i j u w : Nat)
    (a b : Spec.Node) (o : Option Spec.Node) :
    (Spec.grammar st).action src toks .assignment p q
      (.alt 1 (.seq [.alt 0 (.seq [.tok i, .val (.node a), .tok j]), .tok u, .val (.node b),
        .opt (o.map (fun c => .seq [.tok w, .val (.node c)]))])) =
      .node (.annAssign a b o 0 (Spec.extra toks p q)) := by
  cases o <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.assignmentAction,
      Spec.annotationValue]

theorem assignment_act1b (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q u w : Nat)
    (a b : Spec.Node) (o : Option Spec.Node) :
    (Spec.grammar st).action src toks .assignment p q
      (.alt 1 (.seq [.alt 1 (.val (.node a)), .tok u, .val (.node b),
        .opt (o.map (fun c => .seq [.tok w, .val (.node c)]))])) =
      .node (.annAssign a b o 0 (Spec.extra toks p q)) := by
  cases o <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.assignmentAction,
      Spec.annotationValue]

end seedbed_python.parser
