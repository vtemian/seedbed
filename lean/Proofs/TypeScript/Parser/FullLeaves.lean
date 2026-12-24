import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadPrimaries
import Proofs.TypeScript.Parser.FullRecord
import Spec.TypeScript.Full.HeadEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.primary

open Spec.TypeScript

theorem read_fixed_leaf_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    {owner : Rule} (leaf : Full.Leaf owner) (tk : token.TokenKind) (k : full.Kind)
    (ht : specTokenKind tk = leaf.token)
    (hd : ∀ (x : token.Token), x.span.start.val ≤ x.span.stop.val ∧
        x.span.stop.val ≤ (specSource src.src).length →
      full.decodeNode (specSource src.src) (full.decode (specSource src.src) s.nodes.val)
        ⟨x.span, full.project ctx, k⟩ = some (.inContext ctx (specSpan x.span) leaf.kind
          (leaf.fields (specToken x)))) (hp : q.depth.val ≠ 0) :
    read_fixed_leaf src s q tk k ⦃ r out => full.NodePost (specSource src.src) s r out
      (leaf.read ctx q.pos.val (Full.Read.scan src.spec q.pos.val .normal ctx.mode)) ⦄ := by
  have hn : q.depth ≠ 0#usize := by scalar_tac
  rw [read_fixed_leaf, ite_eq_right hn, hm, Full.Read.scan]
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have hk : specTokenKind x.kind = (specToken x).kind := rfl
    simp only [kind_eq, Std.bind_ok, ht, hk, decide_eq_true_eq, specScan, Full.Leaf.read]
    by_cases hit : (specToken x).kind = leaf.token
    · simp only [ite_eq_left hit, hc, Full.Leaf.hit]
      exact record_spec h h32 (hd x (reader.scanned_bounds (x := x) hi.symm)) rfl
    · simp only [ite_eq_right hit, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩

theorem fixed_leaf_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    {owner : Rule} (leaf : Full.Leaf owner) (tk : token.TokenKind) (k : full.Kind)
    (ht : specTokenKind tk = leaf.token)
    (hd : ∀ (x : token.Token), x.span.start.val ≤ x.span.stop.val ∧
        x.span.stop.val ≤ (specSource src).length →
      full.decodeNode (specSource src) (full.decode (specSource src) s.nodes.val)
        ⟨x.span, full.project ctx, k⟩ = some (.inContext ctx (specSpan x.span) leaf.kind
          (leaf.fields (specToken x)))) (hp : q.depth.val ≠ 0) :
    fixed_leaf src s q tk k ⦃ r out => full.NodePost (specSource src) s r out
      (leaf.read ctx q.pos.val (Initial.scan (specSource src) q.pos.val .normal ctx.mode)) ⦄ := by
  rw [fixed_leaf]
  simpa only [reader.Input.scan_plain] using
    read_fixed_leaf_spec ⟨src, none⟩ s q ctx hm hc h h32 leaf tk k ht hd hp

theorem read_fixed_zero {src : reader.Input} {s : full.Parser} {q : full.Request}
    {tk : token.TokenKind} {k : full.Kind} (h : s.log.Valid) (hz : q.depth.val = 0) :
    read_fixed_leaf src s q tk k ⦃ r out => full.NodePost (specSource src.src) s r out
      (.fail .exhausted) ⦄ := by
  rw [read_fixed_leaf, ite_eq_left (show q.depth = 0#usize by scalar_tac), WP.spec_ok]
  exact ⟨.refl h, rfl⟩

theorem fixed_zero {src : Slice U8} {s : full.Parser} {q : full.Request}
    {tk : token.TokenKind} {k : full.Kind} (h : s.log.Valid) (hz : q.depth.val = 0) :
    fixed_leaf src s q tk k ⦃ r out => full.NodePost (specSource src) s r out
      (.fail .exhausted) ⦄ := by
  rw [fixed_leaf]
  exact read_fixed_zero h hz

theorem read_this_expression_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_this_expression src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .this_expression ctx q.pos.val) ⦄ := by
  unfold read_this_expression
  cases hd : q.depth.val with
  | zero => exact read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_this_expression]
    refine read_fixed_leaf_spec src s q ctx hm hc h h32 Full.thisLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.thisLeaf]

theorem parse_this_expression_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_this_expression src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .this_expression ctx q.pos.val) ⦄ := by
  rw [parse_this_expression]
  simpa only [reader.Input.run_plain] using
    read_this_expression_spec ⟨src, none⟩ s q ctx hm hc h h32

theorem read_super_keyword_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_super_keyword src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .super_keyword ctx q.pos.val) ⦄ := by
  unfold read_super_keyword
  cases hd : q.depth.val with
  | zero => exact read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_super_keyword]
    refine read_fixed_leaf_spec src s q ctx hm hc h h32 Full.superLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.superLeaf]

theorem parse_super_keyword_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_super_keyword src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .super_keyword ctx q.pos.val) ⦄ := by
  rw [parse_super_keyword]
  simpa only [reader.Input.run_plain] using
    read_super_keyword_spec ⟨src, none⟩ s q ctx hm hc h h32

theorem read_private_name_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_private_name src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .private_name ctx q.pos.val) ⦄ := by
  unfold read_private_name
  cases hd : q.depth.val with
  | zero => exact read_fixed_zero h hd
  | succ d =>
    rw [Full.Read.run_private_name]
    refine read_fixed_leaf_spec src s q ctx hm hc h h32 Full.privateLeaf _ _ rfl ?_ (by simp [hd])
    intro x hb
    simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, Full.privateLeaf]

theorem parse_private_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_private_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .private_name ctx q.pos.val) ⦄ := by
  rw [parse_private_name]
  simpa only [reader.Input.run_plain] using
    read_private_name_spec ⟨src, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.primary
