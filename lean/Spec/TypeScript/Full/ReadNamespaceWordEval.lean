import Spec.TypeScript.Full.ReadSigned
import Spec.TypeScript.Full.NamespaceWordEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

def namespaceNameReply (src : Input) (ctx : Context) (pos : Nat) (exporting : Bool)
    (answer : Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if (if exporting then moduleNameToken t else typeParameterName ctx t) || t.kind == .eof then
      cutReply pos answer
    else .fail (.syntaxError t.span.start)

theorem namespaceName_committed (exporting : Bool) (answer : Reply Node) :
    namespaceNameReply src ctx pos exporting answer ≠ .fail .miss := by
  unfold namespaceNameReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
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
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rw [hs] at h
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

def namespaceWordReply (src : Input) (ctx : Context) (pos d : Nat) (exporting : Bool) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok star =>
    if star.kind = .star then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes star.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok kw =>
        if kw.kind = .kwAs then
          if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
            .fail (.syntaxError kw.span.start)
          else
            namespaceWordFinish ctx pos exporting star kw
              (namespaceNameReply src ctx kw.span.stop exporting
                (if exporting then Read.run grammar src d .module_export_name ctx kw.span.stop
                 else Read.run grammar src d .identifier_reference ctx kw.span.stop))
        else if exporting then .fail .miss else .fail (.syntaxError kw.span.start)
    else .fail .miss

theorem namespaceWord_without_as (d : Nat) (exporting : Bool) {star next : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok star) (hk : star.kind = .star)
    (ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes star.span.stop .normal = .ok next) (hn : next.kind ≠ .kwAs) :
    namespaceWordReply src ctx pos d exporting =
      if exporting then .fail .miss else .fail (.syntaxError next.span.start) := by
  simp [namespaceWordReply, hs, hk, ht, hn]

theorem eval_moduleIdentifier {r : Rule} :
    Doc.eval src.entry src.bytes call ctx pos (moduleIdentifier (r := r)) =
      namespaceNameReply src ctx pos false (call .identifier_reference ctx pos) := by
  rw [moduleIdentifier, Doc.eval, Doc.eval, Doc.eval, Doc.eval, namespaceNameReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (typeParameterName ctx t || t.kind == .eof)
    · rfl
    · simp only [↓reduceIte, Doc.eval_cut, Doc.eval_ref]
      cases cutReply pos (call .identifier_reference ctx pos) <;> rfl

theorem run_namespace_import (d : Nat) :
    Read.run grammar src (d + 1) .namespace_import ctx pos = namespaceWordReply src ctx pos d false := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namespaceImport = _
  rw [namespaceImport, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval,
    namespaceWordReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok star =>
    by_cases hs : star.kind = .star
    · have he : star.kind ≠ .eof := by rw [hs]; decide
      simp only [ite_eq_left (And.intro hs he), ite_eq_left hs]
      rw [Doc.eval, eval_moduleKeyword (src := src) .kwAs (by decide)]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes star.span.stop .normal with
      | error => rfl
      | ok kw =>
        by_cases hk : kw.kind = .kwAs
        · simp only [ite_eq_left hk]
          cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced))
          · simp only [Bool.false_eq_true, ↓reduceIte, eval_moduleIdentifier (src := src)]
            cases namespaceNameReply src ctx kw.span.stop false
              (Read.run grammar src d .identifier_reference ctx kw.span.stop) <;> rfl
          · rfl
        · simp [hk, markReply]
    · simp [hs, markReply]

theorem run_namespace_export (d : Nat) :
    Read.run grammar src (d + 1) .namespace_export ctx pos = namespaceWordReply src ctx pos d true := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namespaceExport = _
  rw [namespaceExport, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval,
    namespaceWordReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok star =>
    by_cases hs : star.kind = .star
    · have he : star.kind ≠ .eof := by rw [hs]; decide
      simp only [ite_eq_left (And.intro hs he), ite_eq_left hs]
      rw [Doc.eval, eval_typeKeyword (src := src) .kwAs (by decide)]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes star.span.stop .normal with
      | error => rfl
      | ok kw =>
        by_cases hk : kw.kind = .kwAs
        · simp only [ite_eq_left hk]
          cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced))
          · simp only [Bool.false_eq_true, ↓reduceIte, requiredSpecifierName,
              Doc.eval, namespaceNameReply]
            cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
            | error => rfl
            | ok t =>
              dsimp only
              cases (moduleNameToken t || t.kind == .eof)
              · rfl
              · simp only [↓reduceIte]
                cases Read.run grammar src d .module_export_name ctx kw.span.stop with
                | fail reason => cases reason <;> rfl
                | hit => rfl
          · rfl
        · simp [hk, markReply]
    · simp [hs, markReply]

end Spec.TypeScript.Full.Read
