import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.NamedEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

def namespaceNameReply (src : Source) (ctx : Context) (pos : Nat) (exporting : Bool)
    (answer : Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if (if exporting then moduleNameToken t else typeParameterName ctx t) || t.kind == .eof then
      cutReply pos answer
    else .fail (.syntaxError t.span.start)

theorem namespaceName_committed (exporting : Bool) (answer : Reply Node) :
    namespaceNameReply src ctx pos exporting answer ≠ .fail .miss := by
  unfold namespaceNameReply
  cases scan src pos .normal ctx.mode with
  | error => simp
  | ok t =>
    dsimp only
    cases ((if exporting then moduleNameToken t else typeParameterName ctx t) || t.kind == .eof)
    · simp
    · cases answer with
      | fail reason => cases reason <;> simp [cutReply]
      | hit => simp [cutReply]

theorem namespaceName_hit {exporting : Bool} {answer : Reply Node} {name : Node}
    {stop : Nat} {tr : Derivation}
    (h : namespaceNameReply src ctx pos exporting answer = .hit name stop tr) :
    answer = .hit name stop tr := by
  unfold namespaceNameReply at h
  cases hs : scan src pos .normal ctx.mode <;> rw [hs] at h
  case error => contradiction
  case ok t =>
    dsimp only at h
    by_cases hw : ((if exporting then moduleNameToken t else typeParameterName ctx t) ||
      t.kind == .eof) = true
    · rw [ite_eq_left hw] at h
      cases answer with
      | fail reason => cases reason <;> simp [cutReply] at h
      | hit => exact h
    · rw [ite_eq_right hw] at h
      contradiction

def namespaceWordFinish (ctx : Context) (pos : Nat) (exporting : Bool) (star kw : Token) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop tr =>
    let span : Span := ⟨star.span.start, name.span.stop⟩
    let node := if exporting then Node.inContext ctx span .namespaceExport (.child name .nil)
      else Node.inContext ctx span .namespaceImport (.child name .nil)
    let rule := if exporting then Rule.namespace_export else Rule.namespace_import
    .hit node stop ⟨star :: kw :: tr.tokens, ⟨rule, "star", pos, stop⟩ :: tr.marks⟩

def namespaceWordReply (src : Source) (ctx : Context) (pos d : Nat) (exporting : Bool) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok star =>
    if star.kind = .star then
      match scan src star.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok kw =>
        if kw.kind = .kwAs then
          if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
            .fail (.syntaxError kw.span.start)
          else
            namespaceWordFinish ctx pos exporting star kw
              (namespaceNameReply src ctx kw.span.stop exporting
                (if exporting then run grammar src d .module_export_name ctx kw.span.stop
                 else run grammar src d .identifier_reference ctx kw.span.stop))
        else if exporting then .fail .miss else .fail (.syntaxError kw.span.start)
    else .fail .miss

theorem namespaceWord_without_as (d : Nat) (exporting : Bool) {star next : Token}
    (hs : scan src pos .normal ctx.mode = .ok star) (hk : star.kind = .star)
    (ht : scan src star.span.stop .normal ctx.mode = .ok next) (hn : next.kind ≠ .kwAs) :
    namespaceWordReply src ctx pos d exporting =
      if exporting then .fail .miss else .fail (.syntaxError next.span.start) := by
  simp [namespaceWordReply, hs, hk, ht, hn]

theorem eval_moduleKeyword {r : Rule} (k : TokenKind) (hn : k ≠ .eof) :
    eval src call ctx pos (moduleKeyword (r := r) k) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = k then
          if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
            .fail (.syntaxError t.span.start)
          else .hit t t.span.stop { tokens := [t] }
        else .fail (.syntaxError t.span.start) := by
  rw [moduleKeyword, eval, eval, signatureDelimiter, eval, eval]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = k
    · have hb : (t.kind == k) = true := by simp [hk]
      simp only [hb, ↓reduceIte, eval_typeKeyword k hn, hs, ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
    · simp [hk]

theorem eval_moduleIdentifier {r : Rule} :
    eval src call ctx pos (moduleIdentifier (r := r)) =
      namespaceNameReply src ctx pos false (call .identifier_reference ctx pos) := by
  rw [moduleIdentifier, eval, eval, eval, eval, namespaceNameReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (typeParameterName ctx t || t.kind == .eof)
    · rfl
    · simp only [↓reduceIte, eval_cut, eval_ref]
      cases cutReply pos (call .identifier_reference ctx pos) <;> rfl

theorem run_namespace_import (d : Nat) :
    run grammar src (d + 1) .namespace_import ctx pos = namespaceWordReply src ctx pos d false := by
  change eval src (run grammar src d) ctx pos namespaceImport = _
  rw [namespaceImport, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval,
    namespaceWordReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok star =>
    by_cases hs : star.kind = .star
    · have he : star.kind ≠ .eof := by rw [hs]; decide
      simp only [ite_eq_left (And.intro hs he), ite_eq_left hs]
      rw [eval, eval_moduleKeyword .kwAs (by decide)]
      cases scan src star.span.stop .normal ctx.mode with
      | error => rfl
      | ok kw =>
        by_cases hk : kw.kind = .kwAs
        · simp only [ite_eq_left hk]
          cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced))
          · simp only [Bool.false_eq_true, ↓reduceIte, eval_moduleIdentifier]
            cases namespaceNameReply src ctx kw.span.stop false
              (run grammar src d .identifier_reference ctx kw.span.stop) <;> rfl
          · rfl
        · simp [hk, markReply]
    · simp [hs, markReply]

theorem run_namespace_export (d : Nat) :
    run grammar src (d + 1) .namespace_export ctx pos = namespaceWordReply src ctx pos d true := by
  change eval src (run grammar src d) ctx pos namespaceExport = _
  rw [namespaceExport, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval,
    namespaceWordReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok star =>
    by_cases hs : star.kind = .star
    · have he : star.kind ≠ .eof := by rw [hs]; decide
      simp only [ite_eq_left (And.intro hs he), ite_eq_left hs]
      rw [eval, eval_typeKeyword .kwAs (by decide)]
      cases scan src star.span.stop .normal ctx.mode with
      | error => rfl
      | ok kw =>
        by_cases hk : kw.kind = .kwAs
        · simp only [ite_eq_left hk]
          cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced))
          · simp only [Bool.false_eq_true, ↓reduceIte, requiredSpecifierName, eval, namespaceNameReply]
            cases scan src kw.span.stop .normal ctx.mode with
            | error => rfl
            | ok t =>
              dsimp only
              cases (moduleNameToken t || t.kind == .eof)
              · rfl
              · simp only [↓reduceIte]
                cases run grammar src d .module_export_name ctx kw.span.stop with
                | fail reason => cases reason <;> rfl
                | hit => rfl
          · rfl
        · simp [hk, markReply]
    · simp [hs, markReply]

end Spec.TypeScript.Full
