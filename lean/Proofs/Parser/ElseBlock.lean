import Proofs.Parser.ListStatement
import Proofs.Parser.SeqCombinators
import Proofs.Parser.Forced
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem ev_forced_yes (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk : Spec.kindAt toks p = some k)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) x) :
    Eventually (fun n => SQ st src toks n (.forced k :: rest) acc p) x := by
  have : (fun n => SQ st src toks n (.forced k :: rest) acc p) = fun n =>
      SQ st src toks n rest (acc ++ [.tok p]) (p + 1) := by
    funext n
    rw [SQ_forced]
    simp [hk]
  rw [this]
  exact h

theorem sq_forced_none (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat) (hk : Spec.kindAt toks p = some k)
    (h : SQ st src toks f rest (acc ++ [.tok p]) (p + 1) = none) :
    SQ st src toks f (.forced k :: rest) acc p = none := by
  rw [SQ_forced]
  simp [hk, h]

theorem sq_tok_none (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat) (hk : Spec.kindAt toks p = some k)
    (h : SQ st src toks f rest (acc ++ [.tok p]) (p + 1) = none) :
    SQ st src toks f (.tok k :: rest) acc p = none := by
  rw [SQ_tok]
  simp [hk, h]

end

theorem tok_of_kindAt (toks : alloc.vec.Vec token.Token) (s : Parser) (p : Nat) (k : token.TokenKind)
    (ht : s.tokens = toks) (h : Spec.kindAt (specToks toks) p = some k) :
    ∃ hl : p < s.tokens.val.length, (s.tokens.val[p]).kind = k := by
  subst ht
  rw [kindAt_specToks] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨t, ht1, ht2⟩ := h
  have hl : p < s.tokens.val.length := by
    by_contra hc
    simp [hc] at ht1
  refine ⟨hl, ?_⟩
  simp [hl] at ht1
  rw [ht1]
  exact ht2

def elseBlockAlt : Spec.Peg Spec.Rule := .seq [.tok .KwElse, .forced .Colon, .ref .block]

def elseBlockBody : ListFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwElse
  if b
  then
    let i ← pos + 1#usize
    let r1 ← parser.forced state i token.TokenKind.Colon
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      compound.parse_block source state val1 val
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit (alloc.vec.Vec tree.NodeId)))
          (core.convert.FromSame error.ParseError) residual
      ok (r2, state)
  else
    let r1 ← no_match (alloc.vec.Vec tree.NodeId)
    ok (r1, state)

theorem parse_else_block_eq : compound.parse_else_block = viaDescendL elseBlockBody := by
  funext src s pos x
  unfold compound.parse_else_block viaDescendL elseBlockBody
  rfl

theorem else_block_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (vs : List Spec.Node) :
    (Spec.grammar st).action src toks .else_block p q (.alt 0 (.seq [.tok a, .tok b, .val (.nodes vs)])) =
      .nodes vs := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.elseBlockAction]

theorem else_block_body (st : Spec.Stubs) : (Spec.grammar st).body .else_block =
    .choice ([] ++ [elseBlockAlt]) := rfl

theorem else_block_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .else_block = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem else_tail (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos f f' : Nat)
    (hf : f ≤ f') (nodes : View)
    (hk0 : Spec.kindAt (specToks toks) pos = some .KwElse)
    (hk1 : Spec.kindAt (specToks toks) (pos + 1) = some .Colon)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (a : AgreesL st (specSrc src) (specToks toks) .block (pos + 1 + 1) f' nodes r) :
    AgreeV (fun n => cx st (specSrc src) (specToks toks) pos n elseBlockAlt) f
      (fun t hit => ActQL st (specSrc src) (specToks toks) .else_block pos nodes (.alt 0 t) hit)
      nodes.Big r := by
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos n elseBlockAlt) = fun n =>
      SQ st (specSrc src) (specToks toks) n [.tok .KwElse, .forced .Colon, .ref .block] [] pos := rfl
  rw [hF]
  match r, a with
  | .Ok none, a =>
    exact ev_tok_yes st _ _ _ _ _ pos hk0 (ev_forced_yes st _ _ _ _ _ (pos + 1) hk1
      (ev_ref_fail st _ _ .block _ _ _ (ev_run a)))
  | .Ok (some hit), ⟨vs, h1, h2⟩ =>
    refine ⟨.seq [.tok pos, .tok (pos + 1), .val (.nodes vs)],
      ev_tok_yes st _ _ _ _ _ pos hk0 (ev_forced_yes st _ _ _ _ _ (pos + 1) hk1
        (ev_ref_ok st _ _ .block _ _ _ _ _ (ev_run h1) (eventually_const (fun n => rfl)))),
      vs, else_block_actions st _ pos _ _ _ vs, h2⟩
  | .Err (.InvalidSyntax _), a =>
    exact ev_tok_yes st _ _ _ _ _ pos hk0 (ev_forced_yes st _ _ _ _ _ (pos + 1) hk1
      (ev_ref_error st _ _ .block _ _ _ (ev_run a)))
  | .Err (.TooDeep _), a =>
    show SQ st (specSrc src) (specToks toks) f [.tok .KwElse, .forced .Colon, .ref .block] [] pos = none
    exact sq_tok_none st _ _ _ _ _ _ _ hk0 (sq_forced_none st _ _ _ _ _ _ _ hk1
      (ev_ref_none st _ _ .block _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf a))))
  | .Err .TooLarge, a => exact a

theorem else_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .else_block seeds pos.val)
    (he : EndsEof toks) (_hp : pos.val < toks.val.length)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    AltSpecV st toks src seeds pos elseBlockBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n elseBlockAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .else_block pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold elseBlockBody
  step with at_kind_spec s pos .KwElse
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwElse ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with forced_spec toks s i .Colon
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) hg as ⟨r1, hr1, hr1'⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        obtain ⟨off, rfl, hne⟩ := hr1' _ rfl
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_⟩
        show Eventually (fun n => SQ st (specSrc src) (specToks toks) n
          [.tok .KwElse, .forced .Colon, .ref .block] [] pos.val) .error
        rw [hi'] at hne
        exact ev_tok_yes st _ _ _ _ _ pos.val hk' (forced_miss st _ _ _ _ _ _ hne)
    | Continue val1 =>
      simp only [unbranch] at hcf
      subst hcf
      obtain ⟨he1, hk1⟩ := hr1 _ rfl
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Colon := by rw [← hi']; exact hk1
      have hlt2 : val1.val < toks.val.length := by
        obtain ⟨hl1, hkc⟩ := tok_of_kindAt toks s i.val .Colon ht hk1
        have := next_lt_at he ht hl1 hkc (by simp)
        scalar_tac
      step with hB seeds s val1 he (SeedsFit.later hfit (by scalar_tac)) hg hlt2 hml hm hms
        as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
      have hv : val1.val = pos.val + 1 + 1 := by scalar_tac
      rw [hv] at b6
      refine ⟨b1, b2, ?_, ?_, IfOk.and b5 b7, else_tail st toks src pos.val f _ hf _ hk' hk1' r2 b6⟩
      · cases r2 with
        | Ok o =>
          cases o with
          | none => trivial
          | some hit =>
            obtain ⟨c1, c2, c3, c4⟩ := b3
            have := c1
            exact ⟨by scalar_tac, c2, c3.imp (fun h => by scalar_tac) id, c4⟩
        | Err _ => trivial
      · exact b4
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwElse ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, elseBlockAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem else_block_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hB : ListSpec st toks src .block compound.parse_block x) :
    RawSpecL st toks src .else_block elseBlockBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .else_block _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specV st toks src seeds pos x _ _ _ 0 _
      (else_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hB))
  rw [chain_run st _ _ .else_block pos.val [] elseBlockAlt (else_block_not_leftRec st)
    (else_block_body st) n]
  rfl

theorem parse_else_block_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c) :
    ListSpec st toks src .else_block compound.parse_else_block b := by
  rw [parse_else_block_eq]
  exact desc_list_step st toks src .else_block elseBlockBody b
    (fun c hc => else_block_raw_step st toks src c (hB c hc))

end seedbed_python.parser
