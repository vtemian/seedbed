import Proofs.TypeScript.Parser.Cut

namespace seedbed_typescript.parser.«variable»

open Spec.TypeScript Spec.TypeScript.Initial

theorem tok_kind {Out : Rule → Type} {src : Source} {call : Call Out} {ctx : Context}
    {pos q : Nat} {r : Rule} {g : Goal} {k : TokenKind} {t : Token} {tr : Derivation}
    (h : eval (owner := r) src call ctx pos (.tok g k) = .hit t q tr) : t.kind = k := by
  rw [eval] at h
  split at h
  · contradiction
  · split at h
    next hk =>
      cases h
      exact hk.1
    · contradiction

def variableReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (eval (owner := .variable_statement) src call ctx pos (tok .kwConst)) fun kw p =>
  bindReply (cutReply p (eval (owner := .variable_statement) src call ctx p Initial.ident))
    fun key q =>
  bindReply (optReply q (call .annotation ctx q)) fun annot u =>
  bindReply (cutReply u (eval (owner := .variable_statement) src call ctx u (tok .equal))) fun _ v =>
  bindReply (cutReply v (call .expression ctx v)) fun value w =>
  bindReply (cutReply w (eval (owner := .variable_statement) src call ctx w (tok .semicolon)))
    fun semi stop =>
  let decl := Node.mk ⟨key.span.start, value.span.stop⟩ (.variableDeclaration key annot value)
  let decls := Items.mk ⟨kw.span.stop, value.span.stop⟩ [decl] false
  let group := Node.mk ⟨kw.span.start, value.span.stop⟩ (.variableDeclarationList kw.kind decls)
  .hit (.mk ⟨kw.span.start, semi.span.stop⟩ (.variableStatement group)) stop {}

theorem run_variable (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .variable_statement ctx pos =
      markReply .variable_statement "const" pos (variableReply src ctx depth pos) := by
  change eval (owner := .variable_statement) src (run grammar src depth) ctx pos
    (.tag ⟨"const", by decide⟩
      (.map (fun (kw, key, annot, _, value, semi) =>
        let decl := Node.mk ⟨key.span.start, value.span.stop⟩ (.variableDeclaration key annot value)
        let decls := Items.mk ⟨kw.span.stop, value.span.stop⟩ [decl] false
        let group := Node.mk ⟨kw.span.start, value.span.stop⟩ (.variableDeclarationList kw.kind decls)
        Node.mk ⟨kw.span.start, semi.span.stop⟩ (.variableStatement group))
        (tok .kwConst ⋄ .cut Initial.ident ⋄ opt (.ref .annotation) ⋄ .cut (tok .equal) ⋄
          .cut (.ref .expression) ⋄ .cut (tok .semicolon)))) = _
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_cut, eval_opt, eval_ref, bindReply_assoc, bindReply_pure]
  rfl

end seedbed_typescript.parser.«variable»
