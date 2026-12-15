import Proofs.Parser.DefinitionFunctionCore
import Proofs.Parser.DefinitionClassDefStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (src : List Nat) (toks : List Spec.Tok) (p : Nat)

theorem fn_chain_eq (n : Nat) :
    chainTo ([fnAlt0].map (cx src toks p n)) 0 (cx src toks p n fnAlt1) =
      (cx src toks p n (fnAltOf toks p)).bind (chooseNext (fnIdx toks p) (some .fail)) := by
  by_cases hk : Spec.kindAt toks p = some .KwAsync
  · have hne : Spec.kindAt toks p ≠ some .KwDef := by rw [hk]; simp
    have h0 : cx src toks p n fnAlt0 = some .fail := by
      simp [fnAlt0, cx_seq, SQ_tok, hne]
    simp [chainTo, h0, chooseNext, fnAltOf, fnIdx, hk]
  · have h1 : cx src toks p n fnAlt1 = some .fail := by
      simp [fnAlt1, cx_seq, SQ_tok, hk]
    simp [chainTo, h1, chooseNext, fnAltOf, fnIdx, hk]

theorem fn_run_succ (m : Nat) :
    Spec.run Spec.pythonGrammar src toks (m + 1) [] p .function_def_raw =
      ((cx src toks p m (fnAltOf toks p)).bind (chooseNext (fnIdx toks p) (some .fail))).map
        (Spec.ruleRes Spec.pythonGrammar src toks .function_def_raw p) := by
  rw [chain_run src toks .function_def_raw p [fnAlt0] fnAlt1 (fn_not_leftRec) (fn_body) m,
    fn_chain_eq]

theorem fn_run_ok (e : Nat) (t : Spec.PTree Spec.Value) (n : Spec.Node)
    (h : Eventually (fun m => cx src toks p m (fnAltOf toks p)) (.ok t e))
    (ha : Spec.pythonGrammar.action src toks .function_def_raw p e (.alt (fnIdx toks p) t) = .node n) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .function_def_raw)
      (.ok (.val (.node n)) e) := by
  obtain ⟨n0, hn⟩ := h
  refine ⟨n0 + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  beta_reduce
  rw [fn_run_succ]
  simp [hn m' hm', chooseNext, Spec.ruleRes, ha]

theorem fn_run_fail
    (h : Eventually (fun m => cx src toks p m (fnAltOf toks p)) .fail) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .function_def_raw) .fail := by
  obtain ⟨n0, hn⟩ := h
  refine ⟨n0 + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  beta_reduce
  rw [fn_run_succ]
  simp [hn m' hm', chooseNext, Spec.ruleRes]

theorem fn_run_err
    (h : Eventually (fun m => cx src toks p m (fnAltOf toks p)) .error) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .function_def_raw) .error := by
  obtain ⟨n0, hn⟩ := h
  refine ⟨n0 + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  beta_reduce
  rw [fn_run_succ]
  simp [hn m' hm', chooseNext, Spec.ruleRes]

theorem fn_run_none (f : Nat) (h : cx src toks p f (fnAltOf toks p) = none) :
    Spec.run Spec.pythonGrammar src toks f [] p .function_def_raw = none := by
  cases f with
  | zero => simp [Spec.run]
  | succ m =>
    rw [fn_run_succ]
    have hm : cx src toks p m (fnAltOf toks p) = none := by
      cases hc : cx src toks p m (fnAltOf toks p) with
      | none => rfl
      | some x =>
        have := cx_mono src toks p (fnAltOf toks p) m (m + 1) (by scalar_tac) x hc
        beta_reduce at this
        rw [h] at this
        cases this
    simp [hm]

theorem fn_raw_fail_at (h0 : Spec.kindAt toks p ≠ some .KwDef) (h1 : Spec.kindAt toks p ≠ some .KwAsync) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .function_def_raw) .fail :=
  fn_run_fail src toks p (eventually_const (fun n => by
    simp [fnAltOf, h1, fnAlt0, cx_seq, SQ_tok, h0]))

end

theorem fn_chain_agree (src : List Nat) (toks : List Spec.Tok) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Agree (fun n => cx src toks p n (fnAltOf toks p)) f
      (fun t hit => Q (.alt (fnIdx toks p) t) hit) L r) :
    Agree (fun n => chainTo ([fnAlt0].map (cx src toks p n)) 0 (cx src toks p n fnAlt1)) f Q L r := by
  have e : (fun n => chainTo ([fnAlt0].map (cx src toks p n)) 0 (cx src toks p n fnAlt1)) =
      fun n => (cx src toks p n (fnAltOf toks p)).bind (chooseNext (fnIdx toks p) (some .fail)) :=
    funext (fun n => fn_chain_eq src toks p n)
  rw [e]
  exact agree_last h

def fnRawBody : RuleFn := fun src s pos x =>
  definition.function_with_decorators src s pos x (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId))

theorem parse_function_def_raw_eq : definition.parse_function_def_raw = viaDescend fnRawBody := by
  funext src s pos x
  unfold definition.parse_function_def_raw viaDescend fnRawBody
  rfl

theorem fn_raw_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hL : ListSpec toks src .type_params type_param.parse_type_params x)
    (hP : RuleSpec toks src .params parameter.parse_params x)
    (hE : RuleSpec toks src .expression expression.parse_expression x)
    (hF : RuleSpec toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec toks src .block compound.parse_block x) :
    AltSpecS toks src seeds pos fnRawBody x
      (fun n => chainTo ([fnAlt0].map (cx (specSrc src) (specToks toks) pos.val n)) 0
        (cx (specSrc src) (specToks toks) pos.val n fnAlt1)) f
      (ActQ (specSrc src) (specToks toks) .function_def_raw pos.val) := by
  intro s hg hml hm hms
  unfold fnRawBody
  refine WP.spec_mono (fn_core toks src seeds hr pos x f hf hfit he hL hP hE hF hB _ [] s hg hml hm
    hms (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.new] using MeansAll.nil _)) ?_
  rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨a1, a2, a3, a4, a5, fn_chain_agree _ _ pos.val f (agree_mono_q a6 ?_)⟩
  intro t hit ⟨n, hn, hmn⟩
  refine ⟨n, hn, ?_⟩
  rw [(fn_action_node _ _ _ _ _ _ _ hn).1] at hmn
  exact hmn

theorem fn_raw_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hL : ListSpec toks src .type_params type_param.parse_type_params x)
    (hP : RuleSpec toks src .params parameter.parse_params x)
    (hE : RuleSpec toks src .expression expression.parse_expression x)
    (hF : RuleSpec toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec toks src .block compound.parse_block x) :
    RawSpecS toks src .function_def_raw fnRawBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS toks src seeds .function_def_raw _ x pos s _ (fun n => ?_) hg hml hm hms
    (fn_raw_alt toks src seeds hr pos x _ (by scalar_tac) hfit he hL hP hE hF hB)
  rw [chain_run _ _ .function_def_raw pos.val [fnAlt0] fnAlt1 (fn_not_leftRec) (fn_body) n]

theorem parse_function_def_raw_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec toks src .type_params type_param.parse_type_params c)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec toks src .params parameter.parse_params c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .func_type_comment definition.parse_func_type_comment c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec toks src .block compound.parse_block c) :
    StmtSpec toks src .function_def_raw definition.parse_function_def_raw b := by
  rw [parse_function_def_raw_eq]
  exact desc_stmt_step toks src .function_def_raw fnRawBody b
    (fun c hc => fn_raw_raw_step toks src hr c (hL c hc) (hP c hc) (hE c hc) (hF c hc) (hB c hc))

end seedbed_python.parser
