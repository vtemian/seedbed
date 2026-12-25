import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverConstructorWord
import Proofs.TypeScript.Parser.DriverFunctionTypes
import Proofs.TypeScript.Parser.DriverObjectReady
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_special

open Spec.TypeScript object_entry

variable {src : reader.Input} {s : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {kw : token.Token}

private theorem signature_spec [src.Fresh] (label : String)
    (h : Ready src s s q ctx {})
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken kw)) :
    signature s q kw ⦃ next u => Nodes src s q
      (Full.constructorTail src.spec ctx q.pos.val q.depth.val (call src q)
        label (specToken kw)) next u ⦄ := by
  simp only [signature, trace.Trace.checkpoint, Std.bind_ok, Full.constructorTail]
  step with trace.Trace.push_entries s.log kw h.valid as ⟨r, log, push⟩
  rcases push with ⟨rfl, rfl, top⟩ | ⟨rfl, valid, _, tokens⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h.valid, Or.inr (top ▸ (show s.log.live.val ≤ s.log.slots.val.length
      from h.valid))⟩
  let t := {s with log}
  have more : full.Extends s t := full.Extends.append_log valid tokens
  let key : function_signature.Key := ⟨{q with pos := kw.span.stop}, s.log.live, kw.span.start,
    kw.span.stop, false, false, .Constructor⟩
  let build : Full.FunctionBuilder := fun ts ps ty => .declaration
    (Full.Node.classConstructor ctx kw.span.start.val ts ps ty)
  apply WP.spec_bind (function_signature.types_spec src s t key ctx .ordinary build
    {tokens := [specToken kw]} h.mode h.context h.valid h.wide h.children rfl more
    (by simp [t, tokens]) (reader.scanned_bounds (x := kw) hs).1 rfl rfl .classConstructor)
  intro k done
  rw [WP.spec_ok]
  exact Delivers.tagged .constructor_declaration label q.pos.val done

private theorem quoted_spec [src.Fresh] (h : Ready src s s q ctx {})
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken kw)) :
    quoted src s q kw ⦃ next u => Nodes src s q
        (Full.quotedHead src.spec ctx q.pos.val q.depth.val (call src q)
          (specToken kw)) next u ⦄ := by
  rw [quoted, Full.quotedHead]
  apply WP.spec_bind (constructor_word.decoded_spec src.src kw.span.start)
  intro answer eq
  change answer = Full.quotedName src.spec.bytes kw.span.start.val at eq
  simp only [show (specToken kw).span.start = kw.span.start.val by rfl, ← eq]
  cases answer with
  | none =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h.valid, rfl, rfl⟩
  | some same =>
    simp only [show (specToken kw).span.stop = kw.span.stop.val by rfl]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .Normal s.mode)
    intro next hn
    simp only [specGoal, ← h.mode] at hn
    rw [← hn]
    cases next with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h.valid, rfl⟩
    | Ok item =>
      simp only [kind_eq, Std.bind_ok, specScan, show specTokenKind .LeftParen = .leftParen by rfl,
        show (specToken item).kind = specTokenKind item.kind by rfl]
      by_cases good : specTokenKind item.kind = .leftParen <;> cases same <;>
        simp [good, failed, WP.spec_ok] <;> first
        | exact signature_spec "quoted" h hs
        | exact Delivers.done ⟨.refl h.valid, rfl, rfl⟩

theorem constructor_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    «constructor» src s q ⦃ next u => Nodes src s q
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .constructor_declaration ctx q.pos.val) next u ⦄ := by
  have ready : Ready src s s q ctx {} := ⟨hm, hc, h, h32, ih, .refl h, by simp [groups.recorded]⟩
  rw [«constructor», Full.run_incremental_constructor_declaration _ rfl, Full.classConstructorReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    simp only [kind_eq, specScan, Std.bind_ok, show specTokenKind .KwConstructor = .kwConstructor by rfl,
      show (specToken kw).kind = specTokenKind kw.kind by rfl]
    by_cases key : specTokenKind kw.kind = .kwConstructor
    · have escapeEq := type_word.invalid_escape_eq ctx kw
      rw [← hc] at escapeEq
      simp only [ite_eq_left key, decide_eq_true key, ↓reduceIte, escapeEq, Std.bind_ok]
      split
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      exact signature_spec "keyword" ready hs.symm
    simp only [ite_eq_right key, decide_eq_false key, Bool.false_eq_true, ↓reduceIte, kind_ne,
      Std.bind_ok, show specTokenKind .StringLiteral = .stringLiteral by rfl]
    by_cases word : specTokenKind kw.kind = .stringLiteral
    · simp only [ite_eq_left word, Bool.false_eq_true, ↓reduceIte]
      exact quoted_spec ready hs.symm
    simp [word, failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩

end seedbed_typescript.parser.driver.class_special
