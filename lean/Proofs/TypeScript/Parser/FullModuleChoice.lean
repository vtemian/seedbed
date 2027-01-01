import Proofs.TypeScript.Parser.FullNamedList
import Proofs.TypeScript.Parser.FullNamespaceWord
import Proofs.TypeScript.Parser.FullTag
import Spec.TypeScript.Full.ReadModuleChoiceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.clause

open Spec.TypeScript

theorem read_named_bindings_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_named_bindings src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .named_bindings ctx q.pos.val) ⦄ := by
  unfold read_named_bindings
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    rw [show q.depth.val = d.val + 1 by scalar_tac, Full.Read.run_named_bindings]
    apply full.Post.choice (full.Post.tagged
      (namespace_word.read_namespace_import_spec src s { q with depth := d } ctx hm hc h h32))
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t ht vt
    exact full.Post.tagged (named_list.read_named_imports_spec src t { q with depth := d }
      ctx (by rw [ht, hm]) hc vt h32)

theorem parse_named_bindings_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_named_bindings src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .named_bindings ctx q.pos.val) ⦄ := by
  rw [parse_named_bindings]
  simpa only [reader.Input.run_plain] using
    read_named_bindings_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_export_clause_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_export_clause src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .export_clause ctx q.pos.val) ⦄ := by
  unfold read_export_clause
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    rw [show q.depth.val = d.val + 1 by scalar_tac, Full.Read.run_export_clause]
    apply full.Post.choice (full.Post.tagged
      (named_list.read_named_exports_spec src s { q with depth := d } ctx hm hc h h32))
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t ht vt
    exact full.Post.tagged (namespace_word.read_namespace_export_spec src t { q with depth := d }
      ctx (by rw [ht, hm]) hc vt h32)

theorem parse_export_clause_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_export_clause src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .export_clause ctx q.pos.val) ⦄ := by
  rw [parse_export_clause]
  simpa only [reader.Input.run_plain] using
    read_export_clause_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.clause
