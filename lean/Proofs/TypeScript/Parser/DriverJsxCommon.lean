import Proofs.TypeScript.Parser.DriverJsxRoot
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.JsxPairRun
import Spec.TypeScript.Full.JsxSpreadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx

open Spec.TypeScript

abbrev Run (src : reader.Input) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth

abbrev Goal (src : reader.Input) (s : full.Parser) (depth : Nat) (a : Initial.Reply Full.Node) :=
  Delivers src (depth + 1) (nodePost src s a)

abbrev Trace (s t : full.Parser) (first : Initial.Derivation) :=
  trace.view t.log.entries = trace.view s.log.entries ++ first.observed

variable {src : reader.Input} {s t u : full.Parser} {d : Nat} {n : full.Node} {v : Full.Node}
  {a : Initial.Reply Full.Node} {first last : Initial.Derivation}

theorem concat (ht : Trace s t first) (hu : Trace t u last) :
    Trace s u (first.append last) := by
  simp [Trace, Initial.Derivation.append, hu, ht]

theorem publish_node [src.Fresh] (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : Trace s t first)
    (decode : full.decodeNode src.spec (full.decode src.spec t.nodes.val) n =
      some v)
    (eq : a = .hit v n.span.stop.val first) :
    publish t n ⦃ next out => Goal src s d a next out ⦄ := by
  subst a
  apply WP.spec_mono (driver.publish_spec (s := t) ext.2.1 h32 decode (full.decodeNode_span decode))
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, result⟩)⟩
  · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
  · exact Delivers.done ⟨ext.trans grow, _, _, first, rfl, ⟨p, rfl, result⟩, by rw [same]; exact ht⟩

theorem pending_node [src.Fresh] {r : rule.Rule} (h : s.log.Valid) (ext : full.Extends s t)
    (eq : a = .fail (.pending (rule.decode r))) :
    pending t s.log.live r ⦃ next out => Goal src s d a next out ⦄ :=
  pending_spec h ext eq

theorem reject [src.Fresh] (h : s.log.Valid) (ext : full.Extends s t) (eq : a = .fail .miss) :
    (do let log ← trace.Trace.rewind t.log s.log.live
        let k ← failed .Miss
        ok (k, { t with log })) ⦃ next out => Goal src s d a next out ⦄ := by
  apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  exact Delivers.done ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, eq⟩

theorem missing [src.Fresh] {ctx : Initial.Context} {pos : Usize} (hm : ctx.mode = specMode t.mode)
    (ext : full.Extends s t)
    (eq : a = Full.missingExpressionReply src.spec ctx pos.val) :
    (do let k ← missing_expression src t pos; ok (k, t)) ⦃ next out => Goal src s d a next out ⦄ := by
  rw [eq]
  apply WP.spec_bind (missing_expression_spec src s t ctx pos hm ext (depth := d + 1))
  intro k good
  rw [WP.spec_ok]
  exact good

theorem missing_bind {α : Type} {ctx : Initial.Context} {p : Nat}
    (tail : Full.Node → Nat → Initial.Reply α) (first : Initial.Derivation) :
    Initial.prependReply first (Initial.bindReply
      (Full.missingExpressionReply src.spec ctx p) tail) =
      (match Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes p .normal with
       | .error e => .fail (.lexical e)
       | .ok t => .fail (.syntaxError (if t.kind == .eof then p else t.span.start))) := by
  unfold Full.missingExpressionReply
  cases Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes p .normal <;> rfl

end seedbed_typescript.parser.driver.jsx
