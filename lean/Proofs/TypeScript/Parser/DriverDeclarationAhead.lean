import Proofs.TypeScript.Parser.DriverDeclarationEntry
import Proofs.TypeScript.Parser.DriverDeclarationKinds
import Proofs.TypeScript.Parser.DriverCut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration_ahead

open Spec.TypeScript

private theorem walk_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (fuel : Nat) (q : full.Request) (word : token.Token)
    (hc : q.context = full.project ctx)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken word))
    (bound : src.spec.bytes.length - q.pos.val < fuel) :
    walk_loop src.src src.entry src.ahead src.javascript mode q word =
      ok (Full.declarationWalk src.spec ctx q.pos.val fuel) := by
  induction fuel generalizing q word with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    rw [walk_loop, Full.declarationWalk, hs]
    simp only [arrow_probe.property_eq, Std.bind_ok,
      show (specToken word).kind = specTokenKind word.kind by rfl,
      show (specToken word).span.stop = word.span.stop.val by rfl]
    cases hp : Initial.NameRole.property.accepts (specTokenKind word.kind) with
    | false => rfl
    | true =>
      obtain ⟨item, eq, hn⟩ := file.result_of_spec (reader.scan_doc_spec src word.span.stop .Normal mode)
      simp only [specGoal, ← hm] at hn
      simp only [↓reduceIte, eq, ← hn, Std.bind_ok]
      cases item with
      | Err => rfl
      | Ok next =>
        simp only [specScan, skip_prefix_eq, Std.bind_ok]
        cases Full.declarationPrefixStep (specToken word) (specToken next) with
        | false => exact terminal_eq src mode q ctx word next hm hc
        | true =>
          have lt : q.pos.val < word.span.stop.val :=
            (reader.scan_valid hs).2.2 (Initial.NameRole.accepts_ne_eof hp)
          have hi : word.span.stop.val ≤ src.spec.bytes.length := (reader.scan_valid hs).1.1.bounds.2
          have rest := Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (lt.trans_le hi) lt)
            (Nat.le_of_lt_succ bound)
          exact recur {q with pos := word.span.stop} next hc hn.symm rest

theorem ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    ahead src mode q = ok (Full.declarationAhead src.spec ctx q.pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src q.pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [ahead, eq, Std.bind_ok, Full.declarationAhead, ← hs]
  cases item with
  | Err => rfl
  | Ok word =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken word).kind = specTokenKind word.kind by rfl,
      show specTokenKind .At = .at by rfl]
    by_cases h : specTokenKind word.kind = .at
    · simp [h]
    simp only [ite_eq_right h, walk]
    exact walk_eq src mode ctx hm _ q word hc hs.symm (Nat.lt_succ_self _)

private theorem pair_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (p : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    pair src mode p = ok (Full.Read.modifierPair src.spec ctx p.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src p .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [pair, eq, Std.bind_ok, Full.Read.modifierPair, ← hs]
  cases item with
  | Err => rfl
  | Ok word =>
    simp only [specScan, modifier_eq, Std.bind_ok,
      show (specToken word).kind = specTokenKind word.kind by rfl,
      show (specToken word).span.stop = word.span.stop.val by rfl]
    cases Full.statementModifier (specTokenKind word.kind) with
    | false => rfl
    | true =>
      obtain ⟨item, en, hn⟩ := file.result_of_spec (reader.scan_doc_spec src word.span.stop .Normal mode)
      simp only [specGoal, ← hm] at hn
      simp only [↓reduceIte, en, ← hn, Std.bind_ok]
      cases item with
      | Err => rfl
      | Ok next =>
        simp only [specScan, yield_expression.preceding_line_break_eq, Std.bind_ok,
          seedbed_typescript.parser.named.property_word_eq]
        cases (specToken next).precedingLineBreak <;> rfl

theorem item_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    item src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .statement_list_item ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_statement_list_item _ rfl, Full.statementAllowed]
  simp only [item, pair_eq src s.mode q.pos ctx hm, ahead_eq src s.mode q ctx hm hc, Std.bind_ok]
  cases Full.Read.modifierPair src.spec ctx q.pos.val <;>
    cases Full.declarationAhead src.spec ctx q.pos.val <;>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
  all_goals first
    | exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | exact Delivers.forward (ih s q (.Node .Statement) ctx rfl hm hc h)

theorem declaration_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    declaration src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .declaration ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_declaration _ rfl, Full.declarationReply]
  simp only [declaration, ahead_eq src s.mode q ctx hm hc, Std.bind_ok]
  cases Full.declarationAhead src.spec ctx q.pos.val <;>
    simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
  · exact Delivers.done ⟨.refl h, rfl, rfl⟩
  · exact Delivers.tagged _ _ _ (driver.declaration.after_export_spec src s q ctx hm hc h h32 ih)

end seedbed_typescript.parser.driver.declaration_ahead
