import Proofs.Parser.ElseBlock
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem ev_two_toks (k0 k1 : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk0 : Spec.kindAt toks p = some k0) (hk1 : Spec.kindAt toks (p + 1) = some k1)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.tok p] ++ [.tok (p + 1)]) (p + 1 + 1)) x) :
    Eventually (fun n => SQ st src toks n (.tok k0 :: .tok k1 :: rest) acc p) x :=
  ev_tok_yes st src toks k0 _ _ p hk0 (ev_tok_yes st src toks k1 _ _ (p + 1) hk1 h)

theorem sq_two_toks_none (k0 k1 : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    (hk0 : Spec.kindAt toks p = some k0) (hk1 : Spec.kindAt toks (p + 1) = some k1)
    (h : SQ st src toks f rest (acc ++ [.tok p] ++ [.tok (p + 1)]) (p + 1 + 1) = none) :
    SQ st src toks f (.tok k0 :: .tok k1 :: rest) acc p = none :=
  sq_tok_none st src toks k0 _ _ p f hk0 (sq_tok_none st src toks k1 _ _ (p + 1) f hk1 h)

end

def blockIndentedAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Newline, .tok .Indent, .ref .statements, .tok .Dedent]

def blockBody : ListFn := orElseV compound.block_indented statement.parse_simple_stmts

theorem parse_block_eq : compound.parse_block = viaDescendL blockBody := by
  funext src s pos x
  unfold compound.parse_block viaDescendL blockBody orElseV
  rfl

theorem block_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ a b c vs, (Spec.grammar st).action src toks .block p q
      (.alt 0 (.seq [.tok a, .tok b, .val (.nodes vs), .tok c])) = .nodes vs) ∧
    (∀ vs, (Spec.grammar st).action src toks .block p q (.alt 1 (.seq [.val (.nodes vs)])) = .nodes vs) := by
  refine ⟨fun a b c vs => ?_, fun vs => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.blockAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.blockAction]

theorem block_body (st : Spec.Stubs) : (Spec.grammar st).body .block =
    .choice ([blockIndentedAlt] ++ [passAlt .simple_stmts]) := rfl

theorem block_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .block = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem blk_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos f f' : Nat)
    (hf : f ≤ f') (nodes : View)
    (hk0 : Spec.kindAt (specToks toks) pos = some .Newline)
    (hk1 : Spec.kindAt (specToks toks) (pos + 1) = some .Indent)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (a : AgreesL st (specSrc src) (specToks toks) .statements (pos + 1 + 1) f' nodes r)
    (hne : ∀ hit, r ≠ .Ok (some hit)) :
    AgreeV (fun n => cx st (specSrc src) (specToks toks) pos n blockIndentedAlt) f
      (fun t hit => ActQL st (specSrc src) (specToks toks) .block pos nodes (.alt 0 t) hit)
      nodes.Big r := by
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos n blockIndentedAlt) = fun n =>
      SQ st (specSrc src) (specToks toks) n
        [.tok .Newline, .tok .Indent, .ref .statements, .tok .Dedent] [] pos := rfl
  rw [hF]
  match r, a, hne with
  | .Ok none, a, _ =>
    exact ev_two_toks st _ _ _ _ _ _ _ hk0 hk1 (ev_ref_fail st _ _ .statements _ _ _ (ev_run a))
  | .Ok (some hit), _, hne => exact absurd rfl (hne hit)
  | .Err (.InvalidSyntax _), a, _ =>
    exact ev_two_toks st _ _ _ _ _ _ _ hk0 hk1 (ev_ref_error st _ _ .statements _ _ _ (ev_run a))
  | .Err (.TooDeep _), a, _ =>
    show SQ st (specSrc src) (specToks toks) f
      [.tok .Newline, .tok .Indent, .ref .statements, .tok .Dedent] [] pos = none
    exact sq_two_toks_none st _ _ _ _ _ _ _ _ hk0 hk1
      (ev_ref_none st _ _ .statements _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf a)))
  | .Err .TooLarge, a, _ => exact a

theorem block_indented_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .block seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : ListSpec st toks src .statements statement.parse_statements x) :
    AltSpecV st toks src seeds pos compound.block_indented x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n blockIndentedAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .block pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold compound.block_indented
  step with at_kind_spec s pos .Newline
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b0, hb0⟩
  split
  · rename_i hn
    obtain ⟨hlt, hkk⟩ := hb0.mp hn
    have hk0 := kindAt_of_at toks s pos.val .Newline ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with at_kind_spec s i .Indent
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
    split
    · rename_i hn1
      obtain ⟨hlt1, hkk1⟩ := hb1.mp hn1
      have hk1 := kindAt_of_at toks s i.val .Indent ht hlt1 hkk1
      have hnext1 := next_lt_at he ht hlt1 hkk1 (by simp)
      rw [hi'] at hk1
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = pos.val + 1 + 1 := by scalar_tac
      step with hS seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by scalar_tac) hml hm hms
        as ⟨r, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      rw [hi1'] at g6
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
          exact ⟨g1, g2, trivial, trivial, trivial,
            blk_err st toks src pos.val f _ hf _ hk0 hk1 _ g6 (by simp [resErr])⟩
      | Continue val =>
        simp only [unbranch] at hcf
        subst hcf
        cases val with
        | none =>
          simp only []
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
            blk_err st toks src pos.val f _ hf _ hk0 hk1 _ g6 (by simp)⟩
        | some body =>
          simp only []
          obtain ⟨vs, hsa, hmv⟩ := g6
          obtain ⟨h31, h32, h33, h34⟩ := g3
          step with at_kind_spec s1 body.«end» .Dedent
            (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
          split
          · rename_i hn2
            obtain ⟨hlt2, hkk2⟩ := hb2.mp hn2
            have hk2 := kindAt_of_at toks s1 body.«end».val .Dedent g1.1 hlt2 hkk2
            step as ⟨i2, hi2⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            have hlt2' : body.«end».val < toks.val.length := by rw [← g1.1]; exact hlt2
            have hkt : (toks.val[body.«end».val]).kind = .Dedent := by
              have := g1.1
              subst this
              exact hkk2
            refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac, h33.imp (fun h => by scalar_tac) id, h34⟩,
              ⟨by scalar_tac, by simp only [show i2.val - 1 = body.«end».val by scalar_tac]; exact ⟨hlt2', by rw [hkt]; simp⟩⟩,
              ⟨g5, g7⟩, .seq [.tok pos.val, .tok (pos.val + 1), .val (.nodes vs), .tok body.«end».val], ?_, ?_⟩
            · dsimp only
              rw [hi2]
              exact ev_two_toks st _ _ _ _ _ _ _ hk0 hk1 (ev_ref_ok st _ _ .statements _ _ _ _ _ (ev_run hsa)
                (ev_tok_yes st _ _ _ _ _ _ hk2 (eventually_const (fun n => rfl))))
            · exact ⟨vs, (block_actions st _ _ _).1 _ _ _ vs, hmv⟩
          · rename_i hn2
            have hk2 := kindAt_of_not_at toks s1 body.«end».val .Dedent g1.1 (fun h => hn2 (hb2.mpr h))
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
            refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ?_⟩
            exact ev_two_toks st _ _ _ _ _ _ _ hk0 hk1 (ev_ref_ok st _ _ .statements _ _ _ _ _ (ev_run hsa)
              (ev_tok_no st _ _ _ _ _ _ hk2))
    · rename_i hn1
      have hk1 := kindAt_of_not_at toks s i.val .Indent ht (fun h => hn1 (hb1.mpr h))
      rw [hi'] at hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_tok_yes st _ _ _ _ _ _ hk0
        (ev_tok_no st _ _ _ _ _ _ hk1)⟩
  · rename_i hn
    have hk0 := kindAt_of_not_at toks s pos.val .Newline ht (fun h => hn (hb0.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_tok_no st _ _ _ _ _ _ hk0⟩

theorem block_simple_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .block seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : ListSpec st toks src .simple_stmts statement.parse_simple_stmts x) :
    AltSpecV st toks src seeds pos statement.parse_simple_stmts x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .simple_stmts)) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .block pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hS seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms) ?_
  rintro ⟨r, s2⟩ ⟨b1, b2, b3, b4, b5, b6, b7⟩
  have hF1 : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .simple_stmts)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .simple_stmts).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .simple_stmts)
  have hA1 := agreeV_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ActQL st (specSrc src) (specToks toks) .block pos.val (viewOf s2) (.alt 1 t) hit)
    (agreeV_of_agreesL (agreesL_fuel_le st _ _ .simple_stmts _ _ hf _ b6)
      (Q := fun t hit => ∃ vs, t = .val (.nodes vs) ∧ MeansAll (viewOf s2) hit.value.val vs)
      (fun vs _ h => ⟨vs, rfl, h⟩))
    (fun t hit ⟨vs, htv, hmv⟩ => ⟨vs, by rw [htv]; exact (block_actions st _ pos.val _).2 vs, hmv⟩)
  rw [← hF1] at hA1
  exact ⟨b1, b2, b3, b4, IfOk.and b5 b7, hA1⟩

theorem block_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hSt : ListSpec st toks src .statements statement.parse_statements x)
    (hS : ListSpec st toks src .simple_stmts statement.parse_simple_stmts x) :
    RawSpecL st toks src .block blockBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .block _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseV_spec st toks src seeds pos x _ _ _ _ _ 0 _ (cx_mono st _ _ pos.val _)
      (block_indented_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hSt)
      (last_specV st toks src seeds pos x _ _ _ 1 _
        (block_simple_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hS)))
  rw [chain_run st _ _ .block pos.val [blockIndentedAlt] (passAlt .simple_stmts)
    (block_not_leftRec st) (block_body st) n]
  rfl

theorem parse_block_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hSt : ∀ c, c.val + 1 = b.val → ListSpec st toks src .statements statement.parse_statements c)
    (hS : ∀ c, c.val + 1 = b.val → ListSpec st toks src .simple_stmts statement.parse_simple_stmts c) :
    ListSpec st toks src .block compound.parse_block b := by
  rw [parse_block_eq]
  exact desc_list_step st toks src .block blockBody b
    (fun c hc => block_raw_step st toks src c (hSt c hc) (hS c hc))

end seedbed_python.parser
