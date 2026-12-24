import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModuleBlockRun
import Spec.TypeScript.Full.NamespaceLead
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

def namespaceRoot (ctx : Context) (ns : Bool) (start : Nat)
    (first : Node) (names : List Node) (block : Node) : Node :=
  Node.moduleNode ⟨start, block.span.stop⟩ { Flags.ofContext ctx with namespaceKeyword := ns }
    first (some (names.foldr (Node.namespaceSegment ctx ns) block))

def namespaceFinish (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (ns : Bool) (lead : Token × Node) (names : List Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then
      bindReply (cutReply pos (call .module_block ctx pos)) fun block q =>
        .hit (namespaceRoot ctx ns lead.1.span.start lead.2 names block) q {}
    else .fail (.syntaxError t.span.start)

def namespaceRest (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (ns : Bool) (lead : Token × Node) (prior : List Node) (fuel : Nat) : Reply Node :=
  bindReply (gather (call .namespace_segment ctx) pos fuel) fun rest q =>
    namespaceFinish src ctx q call ns lead (prior ++ rest)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {call : Call Value}
  {ns : Bool} {lead : Token × Node} {prior : List Node} {fuel : Nat}

theorem namespaceRest_committed :
    namespaceRest src ctx pos call ns lead prior fuel ≠ .fail .miss := by
  rw [namespaceRest]
  cases hg : gather (call .namespace_segment ctx) pos fuel with
  | fail why => cases why <;> first | exact False.elim (gather_committed hg) | simp [bindReply]
  | hit names q tr =>
    rw [import_bind_hit, namespaceFinish]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => simp [prependReply]
    | ok t =>
      by_cases hl : t.kind = .leftBrace
      · simp only [ite_eq_left hl]
        cases call .module_block ctx q with
        | fail why => cases why <;> simp [cutReply, bindReply, prependReply]
        | hit => simp [cutReply, bindReply, prependReply]
      · simp [hl, prependReply]

theorem namespaceRest_succ (lo : pos ≤ src.bytes.length) :
    let read := Read.run (incremental extra) src d
    namespaceRest src ctx pos read ns lead prior (fuel + 1) =
      match read .namespace_segment ctx pos with
      | .fail .miss => namespaceFinish src ctx pos read ns lead prior
      | .fail why => .fail why
      | .hit n q tr =>
        prependReply tr (namespaceRest src ctx q read ns lead (prior ++ [n]) fuel) := by
  dsimp only
  rw [namespaceRest, gather]
  cases hs : Read.run (incremental extra) src d .namespace_segment ctx pos with
  | fail why =>
    cases why <;> first | rfl | simp [bindReply_pure]
  | hit n q tr =>
    have lt := (Read.incremental_progress (r := .namespace_segment) rfl lo hs).1
    simp only [ite_eq_right (Nat.not_le.mpr lt), namespaceRest]
    cases gather (Read.run (incremental extra) src d .namespace_segment ctx) q fuel with
    | fail => rfl
    | hit rest endPos more =>
      simp only [import_bind_hit, List.append_assoc, List.singleton_append, prependReply_append]

theorem eval_namespaceFinish (ns : Bool) (lead : Token × Node) (names : List Node) :
    bindReply
      (Doc.eval (owner := .namespace_body) src.entry src.bytes call ctx pos
        (.map Prod.snd (.seq (signatureDelimiter .leftBrace) (.cut (.ref .module_block)))))
      (fun block q => .hit (namespaceRoot ctx ns lead.1.span.start lead.2 names block) q {}) =
        namespaceFinish src ctx pos call ns lead names := by
  rw [Doc.eval, Doc.eval, signatureDelimiter, Doc.eval, Doc.eval, namespaceFinish]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .leftBrace
    · simp only [beq_iff_eq, ite_eq_left hk, Doc.eval_cut, Doc.eval_ref]
      cases cutReply pos (call .module_block ctx pos) <;> simp [bindReply, Derivation.append]
    · simp [hk, bindReply]

end Spec.TypeScript.Full
