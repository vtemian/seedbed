import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadMeta
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ImportTypeEval
import Spec.TypeScript.Full.TypeReferenceRun

namespace Spec.TypeScript.Full

open Initial

def importTypeHeadReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Token × Node × Option Node) :=
  markReply .import_type_body "parentheses" pos
    (bindReply (importWord src ctx pos .kwImport) fun kw p =>
      bindReply (typeCloseRequired src ctx p .leftParen) fun _ q =>
        bindReply (cutReply q (call .type ctx q)) fun arg afterArg =>
          bindReply (optReply afterArg (call .import_type_attributes ctx afterArg)) fun attrs last =>
            bindReply (typeCloseReply src ctx last .rightParen) fun _ stop =>
              .hit (kw, arg, attrs) stop {})

def importQualifierReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  markReply .import_type_body "qualifier" pos
    (bindReply (importToken src ctx pos .dot) fun _ q =>
      Read.requiredPropertyReply src ctx q (call .entity_name ctx q))

def importArguments (ctx : Context) (start : Nat) (arg : Node) (attrs name : Option Node)
    (pos : Nat) (child : Reply Delimited) : Reply Node :=
  bindReply (optReply pos (markReply .import_type_body "arguments" pos child)) fun args stop =>
    .hit (Node.imported ctx ⟨start, stop⟩ arg attrs name args) stop {}

def importTypeTailReply (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (arg : Node) (attrs : Option Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (importQualifierReply src ctx pos call)) fun name q =>
    importArguments ctx start arg attrs name q
      (namedTypeArguments src ctx false q (call .type_arguments ctx q))

def importBodyReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  bindReply (importTypeHeadReply src ctx pos call) fun (kw, arg, attrs) q =>
    importTypeTailReply src ctx call kw.span.start arg attrs q

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat}
  {extra : Rule → Bool} {v : Node} {stop : Nat} {tr : Derivation}

private theorem import_cut_property (a : Reply Node) :
    cutReply pos (Read.requiredPropertyReply src ctx pos a) = Read.requiredPropertyReply src ctx pos a :=
  import_cut_stable _ _ (Read.requiredProperty_committed a)

theorem eval_importQualifier :
    Doc.eval src.entry src.bytes call ctx pos importQualifier = importQualifierReply src ctx pos call := by
  simp only [importQualifier, Doc.eval_tag, ite_eq_left (show enabled .import_type_body
      ⟨"qualifier", by decide⟩ ctx = true by rfl), Doc.eval_map, Doc.eval_seq, Doc.eval_cut,
    eval_importToken (src := src) (k := .dot) (by decide), Read.eval_requiredProperty (src := src), Doc.eval_ref,
    bindReply_assoc, bindReply_pure, import_cut_property, importQualifierReply]
  congr 1
  apply congrArg (bindReply _)
  funext _ q
  cases Read.requiredPropertyReply src ctx q (call .entity_name ctx q) <;>
    simp [bindReply, Derivation.append]

private def importHeadValue (input : Token × Enclosed (Node × Option Node)) :=
  (input.1, input.2.value)

private theorem import_mark_map {α β : Type} (f : α → β) (a : Reply α) (r : Rule) (label : String) :
    bindReply (markReply r label pos a) (fun v q => .hit (f v) q {}) =
      markReply r label pos (bindReply a (fun v q => .hit (f v) q {})) := by
  cases a <;> rfl

theorem eval_importHead :
    Doc.eval src.entry src.bytes call ctx pos (.map importHeadValue importTypeHead) =
      importTypeHeadReply src ctx pos call := by
  simp only [Doc.eval_map, importTypeHead, Doc.eval_tag, ite_eq_left (show enabled .import_type_body
      ⟨"parentheses", by decide⟩ ctx = true by rfl), import_mark_map, Doc.eval_seq, Doc.eval_cut,
    eval_importWord (src := src) (k := .kwImport) (by decide), Form.delimited, Doc.eval_opt, Doc.eval_ref,
    eval_importRequired (src := src) (k := .leftParen) (by decide),
    eval_typeCloseReply (src := src) (kind := .rightParen) (by decide), bindReply_assoc, bindReply_pure,
    import_cut_bind, import_cut_hit, import_cut_required, import_cut_close, import_cut_opt,
    import_cut_twice, importHeadValue, importTypeHeadReply]

theorem eval_importBody :
    Doc.eval src.entry src.bytes call ctx pos importTypeBody = importBodyReply src ctx pos call := by
  rw [importBodyReply, ← eval_importHead (src := src)]
  simp only [importTypeBody, Doc.eval_importMap, Doc.eval_map, Doc.eval_seq, Doc.eval_opt, eval_importQualifier (src := src),
    eval_attachedTypeArguments (src := src) (r := .import_type_body) ⟨"arguments", by decide⟩ (by rfl),
    Doc.eval_here, bindReply_assoc, bindReply_pure, importHeadValue, importTypeTailReply, importArguments]

theorem run_incremental_import_type_body (d : Nat) (on : extra .import_type_body = true) :
    Read.run (incremental extra) src (d + 1) .import_type_body ctx pos =
      importBodyReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := importTypeBody) on rfl (by decide), Read.eval]
  exact eval_importBody (src := src) (call := Read.run (incremental extra) src d)

theorem importBody_shape (hit : Read.run (incremental extra) src d .import_type_body ctx pos =
    .hit v stop tr) :
    ∃ start arg attrs name args, v = Node.imported ctx ⟨start, stop⟩ arg attrs name args := by
  cases d with
  | zero => cases hit
  | succ d =>
    have on : extra .import_type_body = true := by
      cases h : extra .import_type_body with
      | true => rfl
      | false =>
        rw [Read.incremental_pending rfl h, ite_eq_right (Nat.succ_ne_zero _)] at hit
        cases hit
    rw [Read.incremental_step (body := importTypeBody) on rfl (by decide), Read.eval] at hit
    change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos importTypeBody = _ at hit
    obtain ⟨kw, _, arg, attrs, _, _, _, name, args, _, _, _, _, _, _, eq, _⟩ := importTypeBody_hit hit
    exact ⟨kw.span.start, arg, attrs, name, args, eq⟩

end Spec.TypeScript.Full
