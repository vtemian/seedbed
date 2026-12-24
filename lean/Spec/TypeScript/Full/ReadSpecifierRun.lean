import Spec.TypeScript.Full.SpecifierRun
import Spec.TypeScript.Full.ReadSpecifierNameRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d : Nat} {r : Rule}

def partBodyReply (src : Input) (ctx : Context) (pos d start : Nat) (typed aliased : Bool) :
    Reply Specifier :=
  if aliased then
    match aliasChoiceReply src ctx pos d (if typed then .kwAs else .kwType) with
    | .fail reason => .fail reason
    | .hit (key, token, name) stop tr => .hit ⟨start, typed, some key, token, name⟩ stop tr
  else
    match specifierNameReply src ctx pos d false with
    | .fail reason => .fail reason
    | .hit (token, name) stop tr => .hit ⟨start, typed, none, token, name⟩ stop tr

def partReply (src : Input) (ctx : Context) (pos d : Nat) (typed aliased : Bool) :
    Reply Specifier :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first =>
    if typed then
      if first.kind = .kwType then
        prependReply {tokens := [first]}
          (partBodyReply src ctx first.span.stop d first.span.start true aliased)
      else .fail .miss
    else partBodyReply src ctx pos d first.span.start false aliased

private theorem eval_aliasPart (label : Alternative r) (typed : Bool)
    (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (aliasPart label typed) =
      markReply r label.val pos (partReply src ctx pos d typed true) := by
  rw [aliasPart, Doc.eval_tag, ite_eq_left active, Doc.eval, Doc.eval, Doc.eval, partReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases typed with
    | false =>
      simp only [aliasedSpecifier, Bool.false_eq_true, ↓reduceIte,
        eval_aliasChoice .kwType (by decide), partBodyReply]
      cases aliasChoiceReply src ctx pos d .kwType with
      | fail => rfl
      | hit pair => rcases pair with ⟨_, _, _⟩; rfl
    | true =>
      simp only [aliasedSpecifier, ↓reduceIte]
      rw [Doc.eval, Doc.eval, tok, Doc.eval, hs]
      by_cases hk : t.kind = .kwType
      · have he : t.kind ≠ .eof := by rw [hk]; decide
        simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, partBodyReply,
          ↓reduceIte, eval_aliasChoice .kwAs (by decide)]
        cases aliasChoiceReply src ctx t.span.stop d .kwAs with
        | fail => rfl
        | hit pair => rcases pair with ⟨_, _, _⟩; rfl
      · simp [hk]

private theorem eval_typedPart (label : Alternative r) (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (.tag label (.map (fun (t, word, name) =>
      Specifier.mk t.span.start true none word name) (.seq (tok .kwType) specifierName))) =
      markReply r label.val pos (partReply src ctx pos d true false) := by
  rw [Doc.eval_tag, ite_eq_left active, Doc.eval, Doc.eval, tok, Doc.eval, partReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwType
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, partBodyReply,
        Bool.false_eq_true, ↓reduceIte, eval_specifierName]
      cases specifierNameReply src ctx t.span.stop d false with
      | fail => rfl
      | hit pair => rcases pair with ⟨_, _⟩; rfl
    · simp [hk]

private theorem eval_plainPart (label : Alternative r) (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (.tag label (.map (fun (t, name) =>
      Specifier.mk t.span.start false none t name) specifierName)) =
      markReply r label.val pos (partReply src ctx pos d false false) := by
  rw [Doc.eval_tag, ite_eq_left active, Doc.eval, eval_specifierName]
  simp only [partReply, partBodyReply, specifierNameReply, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok => cases Read.run grammar src d .module_export_name ctx pos <;> rfl

def specifierBranches (src : Input) (ctx : Context) (pos d : Nat) (r : Rule)
    (value aliasLabel typed typeAlias : String) : Reply Specifier :=
  choiceReply (markReply r typeAlias pos (partReply src ctx pos d true true))
    (choiceReply (markReply r aliasLabel pos (partReply src ctx pos d false true))
      (choiceReply (markReply r typed pos (partReply src ctx pos d true false))
        (markReply r value pos (partReply src ctx pos d false false))))

def specifierPartsReply (src : Input) (ctx : Context) (pos d : Nat) (importing : Bool) :
    Reply Specifier :=
  specifierBranches src ctx pos d (if importing then .import_specifier else .export_specifier)
    "value" "alias" "type" "type_alias"

def specifierReply (src : Input) (ctx : Context) (pos d : Nat) (importing : Bool) : Reply Node :=
  specifierFinish ctx importing (specifierPartsReply src ctx pos d importing)

private theorem eval_specifier (importing : Bool) (value aliasLabel typed typeAlias : Alternative r)
    (hv : enabled r value ctx = true) (ha : enabled r aliasLabel ctx = true)
    (ht : enabled r typed ctx = true) (hx : enabled r typeAlias ctx = true) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (specifier importing value aliasLabel typed typeAlias) =
      specifierFinish ctx importing
        (specifierBranches src ctx pos d r value.val aliasLabel.val typed.val typeAlias.val) := by
  have parts : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (specifierParts value aliasLabel typed typeAlias) =
      specifierBranches src ctx pos d r value.val aliasLabel.val typed.val typeAlias.val := by
    dsimp only [specifierParts, specifierBranches]
    rw [Doc.eval_choice, eval_aliasPart _ _ hx, Doc.eval_choice, eval_aliasPart _ _ ha,
      Doc.eval_choice, eval_typedPart _ ht, eval_plainPart _ hv]
  rw [specifier, Doc.eval_mapWithContext, Doc.eval, parts]
  cases specifierBranches src ctx pos d r value.val aliasLabel.val typed.val typeAlias.val with
  | fail => rfl
  | hit part => dsimp only [specifierFinish]; cases Specifier.issue importing ctx part <;> rfl

theorem run_import_specifier (d : Nat) :
    Read.run grammar src (d + 1) .import_specifier ctx pos = specifierReply src ctx pos d true := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos importSpecifier = _
  rw [importSpecifier, eval_specifier] <;> rfl

theorem run_export_specifier (d : Nat) :
    Read.run grammar src (d + 1) .export_specifier ctx pos = specifierReply src ctx pos d false := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos exportSpecifier = _
  rw [exportSpecifier, eval_specifier] <;> rfl

end Spec.TypeScript.Full.Read
