import Proofs.TypeScript.Parser.DriverCommaTail
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.FullNames
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declarations

open Spec.TypeScript

abbrev entries (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth .variable_declaration ctx

theorem ordinary_eq (k : token.TokenKind) :
    name_role.NameRole.Ordinary.accepts k =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
  exact eq

private theorem missing_spec (src : Slice U8) (s : full.Parser) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode s.mode) :
    missing src s (full.project ctx) pos ⦃ r =>
      r = Full.variableMissing (specSource src) ctx pos.val ⦄ := by
  rw [missing, Full.variableMissing]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal s.mode)
  intro first hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases first with
  | Err => rw [WP.spec_ok]; rfl
  | Ok word =>
    simp only [specScan, kind_ne, Std.bind_ok, beq_iff_eq,
      show (specToken word).kind = specTokenKind word.kind by rfl,
      show specTokenKind .KwOf = .kwOf by rfl]
    by_cases hw : specTokenKind word.kind = .kwOf
    case neg => simp [hw]
    simp only [ite_eq_left hw, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (scanner.scan_correct src word.span.stop .Normal s.mode)
    intro nameResult hname
    simp only [specGoal, ← hm] at hname
    rw [show (specToken word).span.stop = word.span.stop.val by rfl, ← hname]
    cases nameResult with
    | Err => rw [WP.spec_ok]; rfl
    | Ok id =>
      simp only [specScan, ordinary_eq, primary.permits_reference_eq, Std.bind_ok,
        show (specToken id).kind = specTokenKind id.kind by rfl]
      cases Initial.NameRole.ordinary.accepts (specTokenKind id.kind) <;>
        cases ctx.permitsReference (specTokenKind id.kind) <;>
        simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
      all_goals try (rw [WP.spec_ok])
      apply WP.spec_bind (scanner.scan_correct src id.span.stop .Normal s.mode)
      intro last hl
      simp only [specGoal, ← hm] at hl
      rw [show (specToken id).span.stop = id.span.stop.val by rfl, ← hl]
      cases last with
      | Err => rw [WP.spec_ok]; rfl
      | Ok close =>
        simp only [kind_eq, WP.spec_ok, specScan]
        apply Bool.eq_iff_iff.mpr
        exact decide_eq_true_iff.trans beq_iff_eq.symm

theorem contents_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kind : full.DeclarationKind) (first : text.Span) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (lo : first.start.val ≤ first.stop.val)
    (hi : first.stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    contents src t q (s.log.live, first) kind ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr (Full.variableContents (specSource src) ctx
        (entries src ctx q.depth.val) kind.spec first.start.val first.stop.val))) k u ⦄ := by
  obtain ⟨_, check, rfl⟩ := file.result_of_spec
    (missing_spec src t ctx first.stop (hm.trans (congrArg specMode ext.1.symm)))
  rw [contents]
  change (do
    let head ← list.begin s.log.live q first
    let b ← missing src t q.context first.stop
    if b then finish t head kind true
    else do
      let x ← comma.next src t.mode (.Declarations kind) head
      ok (x,t)) ⦃ k u => Delivers src (q.depth.val + 1)
        (nodePost src s (Initial.prependReply tr (Full.variableContents (specSource src) ctx
          (entries src ctx q.depth.val) kind.spec first.start.val first.stop.val))) k u ⦄
  simp only [list.begin_eq, hc, check, Std.bind_ok, Full.variableContents]
  let head : list.Head := ⟨s.log.live, first.start, q.depth, full.project ctx,
    ⟨⟨first.stop, first.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  have valid := list.Head.Valid.initial (specSource src) t s.log.live first.start q.depth
    (full.project ctx) first.stop lo hi
  split
  · exact finish_spec src s t head ctx (Full.emptyArrayItems first.stop.val) tr kind true
      rfl h32 ext valid ht
  apply WP.spec_bind (comma.tail_spec src s t (.Declarations kind) head ctx
    (Full.emptyArrayItems first.stop.val) tr q.depth.val
    ((specSource src).length - first.stop.val + 1) h ih hm rfl rfl rfl ext valid ht
    (Nat.lt_succ_self _) h32)
  intro k result
  rw [WP.spec_ok]
  exact result

end seedbed_typescript.parser.driver.declarations
