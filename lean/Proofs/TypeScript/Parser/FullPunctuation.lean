import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadPunctuation
import Proofs.TypeScript.Lexical.LineBreak
import Proofs.TypeScript.Parser.FullLeaves
import Spec.TypeScript.Full.PunctuationEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.punctuation

open Spec.TypeScript

theorem read_empty_statement_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_empty_statement src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .empty_statement ctx q.pos.val) ⦄ := by
  unfold read_empty_statement
  cases hd : q.depth.val with
  | zero => exact primary.read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_empty_statement]
    refine primary.read_fixed_leaf_spec src s q ctx hm hc h h32 Full.emptyStatementLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.emptyStatementLeaf]

theorem parse_empty_statement_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_empty_statement src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .empty_statement ctx q.pos.val) ⦄ := by
  rw [parse_empty_statement]
  simpa only [reader.Input.run_plain] using
    read_empty_statement_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_semicolon_element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_semicolon_element src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .semicolon_element ctx q.pos.val) ⦄ := by
  unfold read_semicolon_element
  cases hd : q.depth.val with
  | zero => exact primary.read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_semicolon_element]
    refine primary.read_fixed_leaf_spec src s q ctx hm hc h h32 Full.semicolonElementLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.semicolonElementLeaf]

theorem parse_semicolon_element_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_semicolon_element src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .semicolon_element ctx q.pos.val) ⦄ := by
  rw [parse_semicolon_element]
  simpa only [reader.Input.run_plain] using
    read_semicolon_element_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_rest_binding_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_rest_binding src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .rest_binding ctx q.pos.val) ⦄ := by
  unfold read_rest_binding
  cases hd : q.depth.val with
  | zero => exact primary.read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_rest_binding]
    refine primary.read_fixed_leaf_spec src s q ctx hm hc h h32 Full.restBindingLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.restBindingLeaf]

theorem parse_rest_binding_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_rest_binding src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .rest_binding ctx q.pos.val) ⦄ := by
  rw [parse_rest_binding]
  simpa only [reader.Input.run_plain] using
    read_rest_binding_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_rest_parameter_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_rest_parameter src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .rest_parameter ctx q.pos.val) ⦄ := by
  unfold read_rest_parameter
  cases hd : q.depth.val with
  | zero => exact primary.read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_rest_parameter]
    refine primary.read_fixed_leaf_spec src s q ctx hm hc h h32 Full.restParameterLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.restParameterLeaf]

theorem parse_rest_parameter_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_rest_parameter src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .rest_parameter ctx q.pos.val) ⦄ := by
  rw [parse_rest_parameter]
  simpa only [reader.Input.run_plain] using
    read_rest_parameter_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_jsdoc_all_type_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsdoc_all_type src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsdoc_all_type ctx q.pos.val) ⦄ := by
  unfold read_jsdoc_all_type
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_jsdoc_all_type, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm
      have hx : specTokenKind x.kind = (specToken x).kind := rfl
      have ht : specTokenKind .Star = Full.jsdocAllTypeLeaf.token := rfl
      simp only [kind_eq, Std.bind_ok, ht, hx, decide_eq_true_eq, specScan, Full.Leaf.read]
      by_cases hk : (specToken x).kind = Full.jsdocAllTypeLeaf.token
      · simp only [ite_eq_left hk, Full.Leaf.hit]
        exact primary.record_spec (v := .inContext ctx (specSpan x.span) .jSDocAllType .nil)
          h h32 (by simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext]) rfl
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_jsdoc_all_type_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsdoc_all_type src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsdoc_all_type ctx q.pos.val) ⦄ := by
  rw [parse_jsdoc_all_type]
  simpa only [reader.Input.run_plain] using
    read_jsdoc_all_type_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_definite_assignment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_definite_assignment src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .definite_assignment ctx q.pos.val) ⦄ := by
  unfold read_definite_assignment
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_definite_assignment, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm
      have hx : specTokenKind x.kind = (specToken x).kind := rfl
      have ht : specTokenKind .Bang = Full.definiteAssignmentLeaf.token := rfl
      simp only [kind_eq, Std.bind_ok, ht, hx, decide_eq_true_eq, specScan,
        Full.Leaf.readSameLine, Full.Leaf.read]
      by_cases hk : (specToken x).kind = Full.definiteAssignmentLeaf.token
      · simp only [ite_eq_left hk]
        step with token.Token.preceding_line_break_spec x as ⟨b, hb'⟩
        subst b
        cases (specToken x).precedingLineBreak
        · simp [Full.Leaf.hit]
          exact primary.record_spec (v := .inContext ctx (specSpan x.span) .exclamationToken .nil)
            h h32 (by simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext]) rfl
        · simp
          exact ⟨.refl h, rfl, rfl⟩
      · simp [hk]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_definite_assignment_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_definite_assignment src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .definite_assignment ctx q.pos.val) ⦄ := by
  rw [parse_definite_assignment]
  simpa only [reader.Input.run_plain] using
    read_definite_assignment_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.punctuation
