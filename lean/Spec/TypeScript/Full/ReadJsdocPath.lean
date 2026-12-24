import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.JsdocPathEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem jsdocPathBoundary_result :
    Doc.eval src.entry src.bytes call ctx pos jsdocPathBoundary =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error _ => .fail (.syntaxError pos)
      | .ok next => if next.leading = [] then .hit () pos {} else .fail (.syntaxError pos) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [jsdocPathBoundary, Doc.eval, hs, Failure.speculate]
  | ok next =>
    cases hl : next.leading <;> simp [jsdocPathBoundary, Doc.eval, hs, hl, Failure.speculate]

def jsdocPathAllowed (src : Input) (mode : Mode) (wordStop stop : Nat) : Bool :=
  if wordStop < stop then
    match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes stop .normal with
    | .error _ => false
    | .ok next => next.leading.isEmpty
  else true

def jsdocNamepathReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwModule then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsdocNamepath with
        | .error e => .fail (.lexical e)
        | .ok t =>
          if t.kind = .jsdocNamepath then
            if jsdocPathAllowed src ctx.mode kw.span.stop t.span.stop then
              .hit (Node.inContext ctx t.span .jSDocNamepathType (.derived .nil)) t.span.stop
                ⟨[t], [⟨.jsdoc_namepath_type, "module", pos, t.span.stop⟩]⟩
            else .fail (.syntaxError t.span.stop)
          else .fail .miss
    else .fail .miss

theorem run_jsdoc_namepath_type (d : Nat) :
    Read.run grammar src (d + 1) .jsdoc_namepath_type ctx pos = jsdocNamepathReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsdocNamepathType = _
  rw [jsdocNamepathType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, Doc.eval,
    jsdocModule, Doc.eval, Doc.eval, Doc.eval, jsdocNamepathReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwModule
    · simp only [beq_iff_eq, ite_eq_left hk]
      by_cases he : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
      · simp only [ite_eq_left he, markReply]
      simp only [ite_eq_right he]
      rw [Doc.eval]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsdocNamepath with
      | error => rfl
      | ok t =>
        by_cases ht : t.kind = .jsdocNamepath
        · have hn : t.kind ≠ .eof := by rw [ht]; decide
          simp only [ite_eq_left (And.intro ht hn), ite_eq_left ht, decide_eq_true_eq,
            jsdocPathAllowed, jsdocPathBoundary_result (src := src)]
          by_cases hx : kw.span.stop < t.span.stop
          · simp only [ite_eq_left hx]
            cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
            | error => rfl
            | ok next =>
              cases hl : next.leading <;> simp [hl, markReply, Derivation.append]
          · simp only [ite_eq_right hx]; rfl
        · simp [ht, markReply]
    · simp [hk, markReply]

end Spec.TypeScript.Full.Read
