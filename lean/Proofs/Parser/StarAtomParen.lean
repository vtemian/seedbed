import Proofs.Parser.StarAtomList
import Proofs.Parser.StarAtomTuple
import Proofs.Parser.TokenAlt
import Proofs.Parser.AtomProds
import Proofs.Parser.Assign
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starNameProd : ProdFn := fun _ s pos => do
  let (r1, state1) ← action.store_name s pos
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let i ← pos + 1#usize
    let r2 ← parser.matched val1 i
    ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem starName_prod (toks : alloc.vec.Vec token.Token) :
    ProdSpec toks (fun sp => .name .Store sp) starNameProd := by
  intro hr src s pos hp hg
  have ht := hg.1
  unfold starNameProd
  step with store_name_exact toks s pos hg hr (by rw [ht]; exact hp) as ⟨r1, s1, h1, h2, h3, h4⟩
  have hrng : (s.tokens.val[pos.val]'(by rw [ht]; exact hp)).range = (toks.val[pos.val]).range := by
    simp only [ht]
  rcases h4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hv⟩
  · step as ⟨cf, hcf⟩
    simp only [unbranch] at hcf
    cases cf with
    | Continue v => cases hcf
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [core.result.Result.Err.injEq] at hcf
        subst hcf
        step*
        subst_vars
        exact ⟨h1, h2, h3, Or.inl ⟨rfl, hbig⟩⟩
  · step as ⟨cf, hcf⟩
    simp only [unbranch] at hcf
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => cases hcf
    | Continue val =>
      simp only [core.result.Result.Ok.injEq] at hcf
      subst hcf
      step*
      refine ⟨h1, h2, h3, Or.inr ⟨id, _, ‹_›, by scalar_tac, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv, hrng]
        exact name_means _ _ _ _ hid

def parenBody : RuleFn := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Lpar
  if b
  then
    let i ← pos + 1#usize
    let (r, state1) ← target.parse_target_with_star_atom source state i budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let r1 ← no_match tree.NodeId
        ok (r1, state1)
      | some inner =>
        let b1 ← parser.«at» state1 inner.«end» token.TokenKind.Rpar
        if b1
        then
          let i1 ← inner.«end» + 1#usize
          let r1 ← parser.matched inner.value i1
          ok (r1, state1)
        else
          let r1 ← no_match tree.NodeId
          ok (r1, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r1, state1)
  else
    let r ← no_match tree.NodeId
    ok (r, state)

def parenAlt : Spec.Peg Spec.Rule := .seq [.tok .Lpar, .ref .target_with_star_atom, .tok .Rpar]

theorem parenActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .star_atom p q (.alt 1 (.seq [.tok a, .val (.node v), .tok b])) =
      .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starAtomAction]

theorem ln_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

theorem ln_yes (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q after : Nat) (v : Spec.Node) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (T : Spec.Res Spec.Value)
    (a : SpecAns st (specSrc src) (specToks toks) N q (.matched (.node v) after))
    (hT : ∀ n, SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val (.node v)]) after = some T) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) T :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simpa [kont, resOf] using hT n))

theorem paren_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .star_atom seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .target_with_star_atom target.parse_target_with_star_atom x) :
    AltSpec st toks src seeds pos parenBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n parenAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_atom pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold parenBody
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n parenAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .target_with_star_atom).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hT seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, ln_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some inner =>
        simp only []
        obtain ⟨v, hsa, hmv⟩ := g6
        step with at_kind_spec s1 inner.«end» .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Rpar g1.1 hlt1 hk1
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[inner.«end».val]'(by rw [← g1.1]; exact hlt1)).kind = .Rpar := by
            have := g1.1
            subst this
            exact hk1
          step as ⟨i1, hi1⟩
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some (⟨inner.value, i1⟩ : Hit tree.NodeId))›
          have e1 : pos.val ≤ i1.val := by have := g3.1; scalar_tac
          have e2 : i1.val ≤ toks.val.length := by scalar_tac
          have e3 : 0 < i1.val := by scalar_tac
          have e4 : i1.val - 1 < toks.val.length := by scalar_tac
          refine ⟨g1, g2, ⟨e1, e2, g3.2.2⟩, ⟨e3, e4, ?_⟩, ⟨g5, g7⟩,
            .seq [.tok pos.val, .val (.node v), .tok inner.«end».val], ?_,
            ⟨v, parenActionHolds st _ _ _ _ _ _, hmv⟩⟩
          · have hpe : i1.val - 1 = inner.«end».val := by scalar_tac
            simp only [hpe, hkt, Spec.isLayoutKind]
          · exact ln_yes st toks src _ _ _ v _ _ _ hsa (fun n => by
              simp [SQ_tok, hk1', SQ_nil, hi1])
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Rpar g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ln_yes st toks src _ _ _ v _ _ _ hsa (fun n => by
            simp [SQ_tok, hk1'])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, parenAlt, Spec.exec, Spec.execSeq, hk'])⟩

end seedbed_python.parser
