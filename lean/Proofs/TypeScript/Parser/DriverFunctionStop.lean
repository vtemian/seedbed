import Proofs.TypeScript.Parser.DriverFunctionPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {ctx scope : Initial.Context}
  {kind : Initial.FunctionKind} {tail : Tail} {build : Full.FunctionBuilder}
  {types : Option Full.Delimited} {ps : Full.Delimited} {first : Initial.Derivation}
  {pos : Usize} {ty : Option full.NodeId} {v : Option Full.Node}

def endReply (src : reader.Input) (q : full.Request) (scope : Initial.Context)
    (pos anchor : Nat) (child : Initial.Reply Full.Node) :
    Full.FunctionTarget → Initial.Reply Full.Node
  | .expression build =>
    Initial.bindReply (Initial.cutReply anchor child) fun block stop => .hit (build block) stop {}
  | .declaration build =>
    Initial.bindReply
      (match child with
       | .hit body p tr => .hit (some body, body.span.stop) p tr
       | .fail .miss =>
         Initial.bindReply (Full.Read.checkedStopReply src.spec scope pos q.depth.val)
           fun stop u => .hit (none, stop) u {}
       | .fail why => .fail why)
      fun pair p => .hit (build pair.1 pair.2) p {}

theorem stop_spec [src.Fresh] (h : Ready src s t tail.head ctx scope kind pos first)
    (valid : tail.Valid src.spec t ctx build types ps)
    (ht : full.resolveOptional (full.decode src.spec t.nodes.val) ty = some v)
    (hi : pos.val ≤ src.spec.bytes.length) :
    after_body src t tail (ty, pos) (.Err (.Parse .Miss)) ⦃ next u => delivers src s tail.head.key.q
      (Initial.prependReply first (endReply src tail.head.key.q scope pos.val tail.head.anchor.val
        (.fail .miss) (build types ps v))) next u ⦄ := by
  rw [after_body, expression_eq, valid.head.own.target types ps v]
  cases eq : build types ps v with
  | expression f =>
    simp only [expressionTarget, Std.bind_ok, ↓reduceIte, failed]
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | declaration f =>
    simp only [expressionTarget, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, endReply]
    let q : full.Request := ⟨pos, tail.head.key.q.depth, tail.head.context⟩
    apply WP.spec_bind (jump.read_checked_stop_spec src t q scope h.mode h.signature h.ext.2.1 hi)
    rintro ⟨r, out⟩ ⟨more, post⟩
    have grow := h.ext.trans more
    cases r with
    | Err e =>
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
      case Miss => exact False.elim (Full.Read.checkedStopReply_committed post.2)
      case TooLarge => exact ⟨grow, post⟩
      all_goals
        refine ⟨grow, ?_⟩
        simp only [q] at post
        rw [post]
        rfl
    | Ok ending =>
      obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
      have ready := h.push (tr := tr) (stop := ending) more limits.1 seen
      simp only [q] at hit
      rw [hit]
      simp only [Initial.bindReply, Initial.prependReply, Initial.Derivation.append, List.append_nil]
      apply emit_spec ready (valid.grow more.2.2.1) (arrow.optional_grow ht more.2.2.1)
        (block := none) rfl limits.2
      rw [eq]
      exact .declaration _ _ _

end seedbed_typescript.parser.driver.function_signature
