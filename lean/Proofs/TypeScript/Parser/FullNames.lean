import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadPrimaries
import Proofs.TypeScript.Parser.FullRecord
import Proofs.TypeScript.Parser.NameRole
import Spec.TypeScript.Full.NameEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.primary

open Spec.TypeScript

theorem permits_reference_eq (ctx : Initial.Context) (k : token.TokenKind) :
    permits_reference (full.project ctx) k = ok (ctx.permitsReference (specTokenKind k)) := by
  cases ha : ctx.flags.awaitContext <;> cases hy : ctx.flags.yieldContext <;>
    simp [permits_reference, full.project, ha, hy, Initial.Context.permitsReference, kind_eq,
      show specTokenKind .KwAwait = .kwAwait by rfl, show specTokenKind .KwYield = .kwYield by rfl]
  all_goals try split
  all_goals try simp_all
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp_all

private def accepts (ctx : Initial.Context) (role : name_role.NameRole) (reference : Bool) :
    TokenKind → Bool :=
  if reference then fun k => (specNameRole role).accepts k && ctx.permitsReference k
  else (specNameRole role).accepts

private theorem name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (owner : Rule) (role : name_role.NameRole) (reference : Bool)
    (answer : Initial.Reply Full.Node) (hz : q.depth.val = 0 → answer = .fail .exhausted)
    (hp : ∀ d, q.depth.val = d + 1 → answer = Full.nameReply owner ctx q.pos.val
      (accepts ctx role reference) (Full.Read.scan src.spec q.pos.val .normal ctx.mode))
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    primary.name src s q role reference ⦃ r out => full.NodePost (specSource src.src) s r out answer ⦄ := by
  unfold primary.name
  split
  next he =>
    rw [WP.spec_ok]
    exact ⟨.refl h, hz (by scalar_tac)⟩
  next he =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hp d hd, hm, Full.Read.scan]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      step with name_role.NameRole.accepts_spec role x.kind as ⟨allow, hk⟩
      change allow = (specNameRole role).accepts (specToken x).kind at hk
      subst allow
      by_cases ha : (specNameRole role).accepts (specToken x).kind = true
      · have hb := reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm
        have hk' : specTokenKind x.kind = (specToken x).kind := rfl
        cases reference <;> cases hg : ctx.permitsReference (specToken x).kind <;>
          simp only [specScan, Full.nameReply, accepts, ha, hc, permits_reference_eq, hk', hg,
            Std.bind_ok, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        all_goals try exact (by rw [WP.spec_ok]; exact ⟨.refl h, rfl, rfl⟩)
        all_goals
          refine record_spec h h32 ?_ rfl
            (by rw [Initial.Derivation.observed_clear _ _ _ _ _ _ quiet.1 quiet.2]; rfl)
          simp [full.decodeNode, hb, full.fullFlags_project, Full.Node.inContext, specToken]
      · rw [ite_eq_right ha, WP.spec_ok]
        refine ⟨.refl h, rfl, ?_⟩
        cases reference <;> simp [Full.nameReply, accepts, specScan, ha]

theorem read_binding_identifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_binding_identifier src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .binding_identifier ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .binding_identifier .Ordinary false
  · intro hd
    rw [hd]
    rfl
  · intro d hd
    rw [hd]
    exact Full.Read.run_binding_identifier d

theorem parse_binding_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_binding_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .binding_identifier ctx q.pos.val) ⦄ := by
  rw [parse_binding_identifier]
  simpa only [reader.Input.run_plain] using
    read_binding_identifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_property_identifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_property_identifier src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .property_identifier ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .property_identifier .Property false
  · intro hd
    rw [hd]
    rfl
  · intro d hd
    rw [hd]
    exact Full.Read.run_property_identifier d

theorem parse_property_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_property_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .property_identifier ctx q.pos.val) ⦄ := by
  rw [parse_property_identifier]
  simpa only [reader.Input.run_plain] using
    read_property_identifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_identifier_reference_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_identifier_reference src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .identifier_reference ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .identifier_reference .Ordinary true
  · intro hd
    rw [hd]
    rfl
  · intro d hd
    rw [hd]
    exact Full.Read.run_identifier_reference d

theorem parse_identifier_reference_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_identifier_reference src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .identifier_reference ctx q.pos.val) ⦄ := by
  rw [parse_identifier_reference]
  simpa only [reader.Input.run_plain] using
    read_identifier_reference_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_label_identifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_label_identifier src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .label_identifier ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .label_identifier .Ordinary true
  · intro hd
    rw [hd]
    rfl
  · intro d hd
    rw [hd]
    exact Full.Read.run_label_identifier d

theorem parse_label_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_label_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .label_identifier ctx q.pos.val) ⦄ := by
  rw [parse_label_identifier]
  simpa only [reader.Input.run_plain] using
    read_label_identifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.primary
