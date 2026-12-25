import Proofs.TypeScript.Parser.DriverSeriesChild
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {depth start : Nat} {pos : Usize} {done : NReply → NReply}

abbrev alternative (src : reader.Input) (head : Head) (ctx : Initial.Context) (depth : Nat)
    (pos : Usize) : NReply :=
  Full.constituentReply src.spec ctx pos.val head.level.spec
    (head.level.spec.read (calls src depth) ctx pos.val)

theorem Ready.fallback_spec [src.Fresh] (h : Ready src s t head ctx depth start pos done) :
    fallback src t head pos ⦃ next u => Goal src s depth start (done (Initial.cutReply pos.val
      (alternative src head ctx depth pos))) next u ⦄ := by
  have probe : head.list.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
  unfold fallback alternative Full.constituentReply
  rw [probe]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, member_eq, request_eq, Std.bind_ok, WP.spec_ok]
    exact h.member_spec
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src pos .TypeDelimiter t.mode)
    intro item hs
    simp only [specGoal, ← h.mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, h.failure _⟩
    | Ok x =>
      simp only [specScan, intersection_eq, type_operator.boundary_eq, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl]
      cases Full.constituentBoundary head.level.spec (specTokenKind x.kind) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, member_eq, request_eq, Std.bind_ok, WP.spec_ok]
        exact h.member_spec
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (annotation.missing_spec src.spec t (child head pos)
          ctx h.context h.ext.2.1 h.wide h.bound)
        rintro ⟨result, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
        · erw [WP.spec_ok]
          exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
        have stop : pos.val = p.span.stop.val := built.1
        have next := h.next u ⟨p, p.span.stop⟩ (Full.Node.missingType ctx pos.val) {} more
          (cursor.Read.Valid.node ⟨rfl, built.2⟩ stop.le)
          stop.le (by simp [same])
        rw [← stop] at next
        exact next

def tryCallable (ctx : Initial.Context) (pos : Nat) (other value : NReply) : NReply :=
  Initial.cutReply pos (Initial.choiceReply (Full.TypeSeries.checked ctx pos value) other)

theorem Ready.callable [src.Fresh] (h : Ready src s t head ctx depth start pos done)
    (k : rule.NodeRule) (phase : Phase) (plain : nodeLike k = true)
    (strict : Full.ranks.strict (rule.decode (.Node k)) = true)
    (shape : phase = .Function pos ∨ phase = .Constructor pos) (other : NReply)
    (miss : ∀ u, Ready src s u head ctx depth start pos done →
      retry src u head phase ⦃ next out => Goal src s depth start
        (done (Initial.cutReply pos.val other)) next out ⦄) :
    Goal src s depth start (done (tryCallable ctx pos.val other
      (nodeRun src.spec depth k ctx pos.val))) (ask head pos k phase) t := by
  apply h.launch k phase plain strict (tryCallable ctx pos.val other)
  · intro why ne
    cases why <;> first | rfl | contradiction
  · intro u more same
    exact miss u (h.grow more same)
  · intro u item v tr more rel lo seen
    have probe : head.list.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
    cases hp : ctx.flags.typeProbe with
    | false =>
      rcases shape with rfl | rfl <;>
        simp only [accept, probe, hp, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok,
          WP.spec_ok, tryCallable, Full.TypeSeries.checked, Initial.choiceReply, Initial.cutReply] <;>
        exact Delivers.done ⟨h.ext.trans more, h.failure _⟩
    | true =>
      simp only [accept, probe, hp, ↓reduceIte, tryCallable, Full.TypeSeries.checked,
        Initial.choiceReply, Initial.cutReply]
      exact h.next u item v tr more rel lo seen

end seedbed_typescript.parser.driver.type_series
