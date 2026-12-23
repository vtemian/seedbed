import Proofs.TypeScript.Parser.DriverFunctionBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx scope : Initial.Context}
  {kind : Initial.FunctionKind} {tail : Tail} {build : Full.FunctionBuilder}
  {types : Option Full.Delimited} {ps : Full.Delimited} {first : Initial.Derivation}
  {pos : Usize} {ty : Option full.NodeId} {v : Option Full.Node}

abbrev finishAt (src : Slice U8) (head : Head) (scope : Initial.Context)
    (kind : Initial.FunctionKind) (pos : Usize) (target : Full.FunctionTarget) :=
  Full.functionFinish (specSource src) scope pos.val head.key.q.depth.val
    (calls src head.key.q) kind head.anchor.val target

private theorem call_body (h : Ready src s t tail.head ctx scope kind pos first)
    (valid : tail.Valid (specSource src) t ctx build types ps)
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (hi : pos.val ≤ (specSource src).length) :
    let head := tail.head
    body tail ty pos ⦃ next => delivers src s head.key.q
      (Initial.prependReply first (endReply src head.key.q scope pos.val head.anchor.val
        (calls src head.key.q .function_body (scope.enter (.functionBody kind)) pos.val)
        (build types ps v))) next t ⦄ := by
  dsimp only
  rw [body, WP.spec_ok]
  let c := scope.enter (.functionBody kind)
  let q : full.Request := ⟨pos, tail.head.key.q.depth, full.project c⟩
  have mode : c.mode = specMode t.mode := (Initial.Context.enter_mode _ _).trans h.mode
  rw [h.gen, h.isAsync, h.signature]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t q (.Node .FunctionBody) c rfl mode rfl h.ext.2.1)
  intro r u post
  simp only [driver.resume, resume_signature, resume]
  exact body_spec h valid ht hi u r post

theorem finish_spec (h : Ready src s t tail.head ctx scope kind pos first)
    (valid : tail.Valid (specSource src) t ctx build types ps)
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (hi : pos.val ≤ (specSource src).length) :
    finish src t tail ty pos ⦃ next u => delivers src s tail.head.key.q
      (Initial.prependReply first (finishAt src tail.head scope kind pos (build types ps v)))
      next u ⦄ := by
  have target := call_body h valid ht hi
  rw [finish, expression_eq, valid.head.own.target types ps v, finishAt]
  cases eq : build types ps v with
  | declaration f =>
    rw [eq] at target
    simp only [expressionTarget, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind target
    intro k done
    rw [WP.spec_ok]
    exact done
  | expression f =>
    rw [eq] at target
    simp only [expressionTarget, Std.bind_ok, ↓reduceIte, Full.functionFinish, Full.functionRequired]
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
        show specTokenKind .LeftBrace = .leftBrace by rfl]
      by_cases brace : specTokenKind x.kind = .leftBrace
      case neg =>
        simp only [ite_eq_right brace, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨h.ext, rfl⟩
      simp only [ite_eq_left brace, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind target
      intro k done
      rw [WP.spec_ok]
      exact done

end seedbed_typescript.parser.driver.function_signature
