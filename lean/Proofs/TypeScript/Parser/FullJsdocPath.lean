import Spec.TypeScript.Full.ReadJsdocPath
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.JsdocPathEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsdoc_path

open Spec.TypeScript

private theorem path_boundary_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (word stop : Usize) :
    path_boundary src mode word stop ⦃ r =>
      r = Full.Read.jsdocPathAllowed src.spec (specMode mode) word.val stop.val ⦄ := by
  unfold path_boundary Full.Read.jsdocPathAllowed
  split
  next =>
    rw [ite_eq_left (show word.val < stop.val by scalar_tac)]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e => simp [specScan]
    | Ok t =>
      simp only [specScan, specToken, alloc.vec.Vec.is_empty, alloc.vec.Vec.length, WP.spec_ok]
      apply Bool.eq_iff_iff.mpr
      simp
  next =>
    simp only [ite_eq_right (show ¬word.val < stop.val by scalar_tac), WP.spec_ok]

theorem read_jsdoc_namepath_type_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsdoc_namepath_type src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsdoc_namepath_type ctx q.pos.val) ⦄ := by
  unfold read_jsdoc_namepath_type
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_jsdoc_namepath_type, Full.Read.jsdocNamepathReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok kw =>
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, type_word.invalid_escape_eq,
        show specTokenKind .KwModule = .kwModule by rfl,
        show specTokenKind kw.kind = (specToken kw).kind by rfl]
      by_cases hk : (specToken kw).kind = .kwModule
      · simp only [ite_eq_left hk]
        by_cases he : (!ctx.flags.typeProbe &&
          ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        simp only [ite_eq_right he]
        step as ⟨path, ht⟩
        simp only [specGoal, Full.Read.scan] at ht
        rw [← ht]
        cases path with
        | Err e =>
          rw [WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        | Ok x =>
          have hb := reader.scanned_bounds (x := x) ht.symm
          simp only [specScan,
            show specTokenKind .JsdocNamepath = .jsdocNamepath by rfl,
            show specTokenKind x.kind = (specToken x).kind by rfl]
          by_cases hp : (specToken x).kind = .jsdocNamepath
          · simp only [ite_eq_left hp]
            step with path_boundary_spec src s.mode kw.span.stop x.span.stop as ⟨b, hv⟩
            subst b
            rw [show (specToken kw).span.stop = kw.span.stop.val by rfl,
              show (specToken x).span.stop = x.span.stop.val by rfl]
            cases Full.Read.jsdocPathAllowed src.spec (specMode s.mode)
              kw.span.stop.val x.span.stop.val
            · simp
              exact ⟨.refl h, rfl⟩
            · simp
              refine primary.record_spec h h32 ?_ rfl
              erw [full.decodeNode, ite_eq_left hb]; rfl
          · simp only [ite_eq_right hp, WP.spec_ok]
            exact ⟨.refl h, rfl, rfl⟩
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_jsdoc_namepath_type_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsdoc_namepath_type src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsdoc_namepath_type ctx q.pos.val) ⦄ := by
  rw [parse_jsdoc_namepath_type]
  simpa only [reader.Input.run_plain] using
    read_jsdoc_namepath_type_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.jsdoc_path
