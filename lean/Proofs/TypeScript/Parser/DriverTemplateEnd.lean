import Proofs.TypeScript.Parser.DriverTemplateFragment
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

private def scanned (t : full.Parser) (f : Flavor) (ctx : Initial.Context)
    (p : cursor.Read) (item : core.result.Result token.Token error.LexError) :
    Result (Step × full.Parser) :=
  match item with
  | .Err e => do
    let next ← failed (.Lexical e)
    ok (next, t)
  | .Ok x =>
    if specTokenKind x.kind = .templateMiddle then recordFragment t f ctx p.node x .TemplateMiddle
    else if specTokenKind x.kind = .templateTail then recordFragment t f ctx p.node x .TemplateTail
    else do
      let next ← failed (.SyntaxError p.stop)
      ok (next, t)

private theorem continuation_eq (src : reader.Input) (t : full.Parser) (f : Flavor)
    (ctx : Initial.Context) (p : cursor.Read) (item : core.result.Result token.Token error.LexError)
    (hs : reader.scan src p.stop f.continuationGoal t.mode = ok item) :
    continuation src t f (full.project ctx) p = scanned t f ctx p item := by
  cases item with
  | Err e =>
    cases f <;> simp only [Flavor.continuationGoal] at hs <;>
      simp only [continuation, hs, Std.bind_ok, scanned]
  | Ok x =>
    cases f <;> simp only [Flavor.continuationGoal] at hs <;>
      simp only [continuation, hs, kind_eq, Std.bind_ok, decide_eq_true_eq, scanned, recordFragment,
        show specTokenKind .TemplateMiddle = .templateMiddle by rfl,
        show specTokenKind .TemplateTail = .templateTail by rfl] <;> rfl

theorem continuation_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (f : Flavor) (ctx : Initial.Context)
    (p : cursor.Read) (value : Full.Node) (first : Initial.Derivation) (depth : Nat)
    (hm : ctx.mode = specMode t.mode) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (rel : full.NodeRel src.spec t p.node value p.node.span.stop.val)
    (gap : p.node.span.stop.val ≤ p.stop.val)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed) :
    continuation src t f (full.project ctx) p ⦃ next u => Delivers src depth (nodePost src s
      (Initial.prependReply first (Full.templateSpanEnd src.spec ctx
        (rule.decode (.Node f.spanRule)) f.target (specGoal f.continuationGoal) value p.stop.val)))
      next u ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec
    (reader.scan_doc_spec src p.stop f.continuationGoal t.mode)
  rw [← hm] at hs
  rw [continuation_eq src t f ctx p item eq, Full.templateSpanEnd, ← hs]
  cases item with
  | Err e =>
    simp only [scanned, failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    have lo := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds.1
    simp only [scanned, specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases mid : specTokenKind x.kind = .templateMiddle
    · simp only [ite_eq_left mid]
      refine recordFragment_spec (lit := .inContext ctx (specSpan x.span) .templateMiddle
        Full.templateFields) h32 ext rel tokens (gap.trans lo) ?_ rfl (by cases f <;> rfl)
      rw [full.decodeNode, ite_eq_left bounds]
      rfl
    simp only [ite_eq_right mid]
    by_cases last : specTokenKind x.kind = .templateTail
    · simp only [ite_eq_left last]
      refine recordFragment_spec (lit := .inContext ctx (specSpan x.span) .templateTail
        Full.templateFields) h32 ext rel tokens (gap.trans lo) ?_ rfl (by cases f <;> rfl)
      rw [full.decodeNode, ite_eq_left bounds]
      rfl
    simp only [ite_eq_right last, failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩

end seedbed_typescript.parser.driver.template
