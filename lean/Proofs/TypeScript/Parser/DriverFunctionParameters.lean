import Proofs.TypeScript.Parser.DriverFunctionResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx scope : Initial.Context}
  {kind : Initial.FunctionKind} {head : Head} {build : Full.FunctionBuilder}
  {types : Option Full.Delimited} {first : Initial.Derivation} {pos : Usize}

private theorem after_parameters_spec (h : Ready src s t head ctx scope kind pos first)
    (valid : head.Valid (specSource src) t ctx build types) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (calls src head.key.q .parameter_list (scope.enter (.parameters kind)) pos.val)) :
    let q := head.key.q
    after_parameters src u head r ⦃ next out => delivers src s q
      (Initial.prependReply first (Initial.bindReply
        (Initial.cutReply head.anchor.val
          (calls src q .parameter_list (scope.enter (.parameters kind)) pos.val))
        fun ps p => Full.functionReturn (specSource src) scope p q.depth.val
          (calls src q) kind head.anchor.val (build types ps))) next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_parameters, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_parameters, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ps, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have ready := h.push (tr := tr) (stop := span.stop) more
      ((Initial.run_hit_le hit).trans rel.cursor.le) seen
    have fields : Tail.Valid (specSource src) u ⟨head, items, span.stop⟩ ctx build types ps :=
      ⟨valid.grow more.2.2.1, rel.inner, rel.bound⟩
    rw [hit, rel.cursor]
    simp only [Initial.cutReply, Full.import_bind_hit, Full.prependReply_append]
    exact result_spec ready fields

theorem parameters_spec (h : Ready src s t head ctx scope kind pos first)
    (valid : head.Valid (specSource src) t ctx build types) :
    parameters src t.mode head pos ⦃ next => delivers src s head.key.q
      (Initial.prependReply first (Full.functionParams (specSource src) scope pos.val
        head.key.q.depth.val (calls src head.key.q) kind head.anchor.val (build types))) next t ⦄ := by
  rw [parameters, Full.functionParams, Full.functionRequired]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases left : specTokenKind x.kind = .leftParen
    case neg =>
      simp only [ite_eq_right left, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    simp only [ite_eq_left left, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    let c := scope.enter (.parameters kind)
    let q : full.Request := ⟨pos, head.key.q.depth, full.project c⟩
    have mode : c.mode = specMode t.mode := (Initial.Context.enter_mode _ _).trans h.mode
    rw [h.signature, h.gen, h.isAsync]
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t q (.Delimited .ParameterList) c rfl mode rfl h.ext.2.1)
    intro r u post
    simp only [driver.resume, resume_signature, resume]
    exact after_parameters_spec h valid u r post

end seedbed_typescript.parser.driver.function_signature
