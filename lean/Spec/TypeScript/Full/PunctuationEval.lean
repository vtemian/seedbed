import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat}

def emptyStatementLeaf : Leaf .empty_statement :=
  ⟨⟨"semicolon", by decide⟩, .semicolon, .emptyStatement, fun _ => .nil⟩

def semicolonElementLeaf : Leaf .semicolon_element :=
  ⟨⟨"semicolon", by decide⟩, .semicolon, .semicolonClassElement, fun _ => .nil⟩

def restBindingLeaf : Leaf .rest_binding :=
  ⟨⟨"dots", by decide⟩, .ellipsis, .dotDotDotToken, fun _ => .nil⟩

def restParameterLeaf : Leaf .rest_parameter :=
  ⟨⟨"dots", by decide⟩, .ellipsis, .dotDotDotToken, fun _ => .nil⟩

def jsdocAllTypeLeaf : Leaf .jsdoc_all_type :=
  ⟨⟨"star", by decide⟩, .star, .jSDocAllType, fun _ => .nil⟩

def definiteAssignmentLeaf : Leaf .definite_assignment :=
  ⟨⟨"bang", by decide⟩, .bang, .exclamationToken, fun _ => .nil⟩

theorem run_empty_statement (d : Nat) :
    run grammar src (d + 1) .empty_statement ctx pos =
      emptyStatementLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := emptyStatementLeaf) ⟨rfl, by decide⟩

theorem run_semicolon_element (d : Nat) :
    run grammar src (d + 1) .semicolon_element ctx pos =
      semicolonElementLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := semicolonElementLeaf) ⟨rfl, by decide⟩

theorem run_rest_binding (d : Nat) :
    run grammar src (d + 1) .rest_binding ctx pos =
      restBindingLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := restBindingLeaf) ⟨rfl, by decide⟩

theorem run_rest_parameter (d : Nat) :
    run grammar src (d + 1) .rest_parameter ctx pos =
      restParameterLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := restParameterLeaf) ⟨rfl, by decide⟩

theorem run_jsdoc_all_type (d : Nat) :
    run grammar src (d + 1) .jsdoc_all_type ctx pos =
      jsdocAllTypeLeaf.read ctx pos (scan src pos .typeDelimiter ctx.mode) :=
  eval_leaf .typeDelimiter (leaf := jsdocAllTypeLeaf) ⟨rfl, by decide⟩

theorem runFrom_jsdoc_all_type (d entry : Nat) :
    runFrom grammar src (d + 1) (some entry) .jsdoc_all_type ctx pos =
      match eval (owner := .jsdoc_all_type) src (runFrom grammar src d (some entry)) ctx pos
          (jsdocToken entry .typeDelimiter (.tok .typeDelimiter .star)) with
      | .fail reason => .fail reason
      | .hit t stop tr => .hit (Node.inContext ctx t.span .jSDocAllType .nil) stop
          { tr with marks := ⟨.jsdoc_all_type, "star", pos, stop⟩ :: tr.marks } := by
  change eval (owner := .jsdoc_all_type) src (runFrom grammar src d (some entry)) ctx pos
    (.tag ⟨"star", by decide⟩ (.mapWithContext (fun ctx t => Node.inContext ctx t.span .jSDocAllType .nil)
      (jsdocToken entry .typeDelimiter (.tok .typeDelimiter .star)))) = _
  rw [eval, ite_eq_left (by rfl), eval_mapWithContext]
  cases eval (owner := .jsdoc_all_type) src (runFrom grammar src d (some entry)) ctx pos
    (jsdocToken entry .typeDelimiter (.tok .typeDelimiter .star)) <;> rfl

def Leaf.readSameLine {r : Rule} (leaf : Leaf r) (ctx : Context) (pos : Nat) : ScanResult → Reply Node
  | .error d => .fail (.lexical d)
  | .ok t => if t.precedingLineBreak then .fail .miss else leaf.read ctx pos (.ok t)

theorem run_definite_assignment (d : Nat) :
    run grammar src (d + 1) .definite_assignment ctx pos =
      definiteAssignmentLeaf.readSameLine ctx pos (scan src pos .normal ctx.mode) := by
  change eval src (run grammar src d) ctx pos definiteAssignment = _
  rw [definiteAssignment, eval, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang <;> cases hl : t.precedingLineBreak <;>
      simp [Leaf.readSameLine, Leaf.read, Leaf.hit, definiteAssignmentLeaf, hk, hl]

end Spec.TypeScript.Full
