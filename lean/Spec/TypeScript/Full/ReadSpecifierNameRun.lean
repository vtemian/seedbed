import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.ReadNamedEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d : Nat} {r : Rule}

def specifierNameReply (src : Input) (ctx : Context) (pos d : Nat) (required : Bool) :
    Reply (Token × Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if required && !(moduleNameToken t || t.kind == .eof) then
      .fail (.syntaxError t.span.start)
    else
      let result := Read.run grammar src d .module_export_name ctx pos
      match if required then cutReply pos result else result with
      | .fail reason => .fail reason
      | .hit name stop tr => .hit (t, name) stop tr

theorem eval_specifierName :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (specifierName (r := r)) =
      specifierNameReply src ctx pos d false := by
  rw [specifierName, Doc.eval, Doc.eval, specifierNameReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Doc.eval_ref]
    cases Read.run grammar src d .module_export_name ctx pos <;> rfl

theorem eval_requiredSpecifierName :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (requiredSpecifierName (r := r)) =
      specifierNameReply src ctx pos d true := by
  rw [requiredSpecifierName, Doc.eval, Doc.eval, Doc.eval, specifierNameReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases (moduleNameToken t || t.kind == .eof)
    · rfl
    · simp only [↓reduceIte, Bool.true_and, Bool.not_true, Bool.false_eq_true, Doc.eval_cut, Doc.eval_ref]
      cases cutReply pos (Read.run grammar src d .module_export_name ctx pos) <;> rfl

def aliasNamesReply (src : Input) (ctx : Context) (pos d : Nat) (required : Bool) :
    Reply (Node × Token × Node) :=
  match Read.run grammar src d .module_export_name ctx pos with
  | .fail reason => .fail reason
  | .hit key next first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | .error e => .fail (.lexical e)
    | .ok marker =>
      if marker.kind = .kwAs then
        if required && (!ctx.flags.typeProbe && (marker.flags.fixed || marker.flags.braced)) then
          .fail (.syntaxError marker.span.start)
        else
          match specifierNameReply src ctx marker.span.stop d required with
          | .fail reason => .fail reason
          | .hit pair stop last =>
            .hit (key, pair) stop (first.append ⟨marker :: last.tokens, last.marks⟩)
      else .fail .miss

theorem eval_aliasNames :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (aliasNames (r := r)) =
      aliasNamesReply src ctx pos d true := by
  rw [aliasNames, Doc.eval, Doc.eval, Doc.eval_ref, aliasNamesReply]
  cases Read.run grammar src d .module_export_name ctx pos with
  | fail => rfl
  | hit key next first =>
    dsimp only
    rw [Doc.eval, Read.eval_typeKeyword (src := src) .kwAs (by decide)]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | error => rfl
    | ok marker =>
      by_cases hk : marker.kind = .kwAs
      · simp only [ite_eq_left hk, Bool.true_and]
        cases (!ctx.flags.typeProbe && (marker.flags.fixed || marker.flags.braced))
        · simp only [Bool.false_eq_true, ↓reduceIte, eval_requiredSpecifierName]
          cases specifierNameReply src ctx marker.span.stop d true <;> rfl
        · rfl
      · simp [hk]

theorem eval_wordAlias {word : TokenKind} {t : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = word) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (wordAlias (r := r) word) =
      aliasNamesReply src ctx pos d false := by
  have hb : (t.kind == word) = true := by simp [hk]
  unfold wordAlias
  simp only [Doc.eval, nextKind, hs, hb, ↓reduceIte, aliasNamesReply]
  cases Read.run grammar src d .module_export_name ctx pos with
  | fail => rfl
  | hit key next first =>
    simp only [tok, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | error => rfl
    | ok marker =>
      by_cases ha : marker.kind = .kwAs
      · have he : marker.kind ≠ .eof := by rw [ha]; decide
        simp only [ite_eq_left (And.intro ha he), ite_eq_left ha, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, eval_specifierName]
        cases specifierNameReply src ctx marker.span.stop d false <;> rfl
      · simp [ha]

def aliasChoiceReply (src : Input) (ctx : Context) (pos d : Nat) (word : TokenKind) :
    Reply (Node × Token × Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => aliasNamesReply src ctx pos d (t.kind != word)

theorem eval_aliasChoice (word : TokenKind) (hn : word ≠ .eof) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (.choice (wordAlias (r := r) word) (.map Prod.snd (.seq (.negative (tok word)) aliasNames))) =
      aliasChoiceReply src ctx pos d word := by
  rw [Doc.eval_choice, aliasChoiceReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [wordAlias, nextKind, Doc.eval, hs, choiceReply]
  | ok t =>
    by_cases hk : t.kind = word
    · have hd : (t.kind != word) = false := by simp [hk]
      have he : t.kind ≠ .eof := hk.symm ▸ hn
      rw [Read.eval_wordAlias (src := src) (ctx := ctx) hs hk]
      simp only [Doc.eval, Doc.eval_negative, tok, hs, ite_eq_left (And.intro hk he),
        negativeReply, hd]
      cases aliasNamesReply src ctx pos d false with
      | fail reason => cases reason <;> rfl
      | hit => rfl
    · have hb : (t.kind == word) = false := by simp [hk]
      have hd : (t.kind != word) = true := by simp [hk]
      simp only [wordAlias, Doc.eval, nextKind, hs, hb, Bool.false_eq_true, ↓reduceIte,
        choiceReply, Doc.eval_negative, tok, hk, false_and, negativeReply, hd, eval_aliasNames]
      cases aliasNamesReply src ctx pos d true <;> rfl

end Spec.TypeScript.Full.Read
