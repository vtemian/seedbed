import Spec.TypeScript.Full.ReadHeads
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.MetaEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

def identifierOrKeywordReply (src : Input) (ctx : Context) (pos : Nat) (property : Reply Node) :
    Reply Node :=
  choiceReply (markReply .identifier_or_keyword "name" pos property)
    (hashIdentifier.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal))

theorem run_identifier_or_keyword (d : Nat) :
    Read.run grammar src (d + 1) .identifier_or_keyword ctx pos =
      identifierOrKeywordReply src ctx pos (Read.run grammar src d .property_identifier ctx pos) := by
  change Doc.eval (owner := .identifier_or_keyword) src.entry src.bytes (Read.run grammar src d) ctx pos
    (.choice (.tag ⟨"name", by decide⟩ (.ref .property_identifier))
      (hashIdentifier.form .normal)) = _
  rw [Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    eval_leaf (src := src) .normal (leaf := hashIdentifier) ⟨rfl, by decide⟩, identifierOrKeywordReply]

def requiredPropertyReply (src : Input) (ctx : Context) (pos : Nat) (answer : Reply Node) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    if propertyWord t || t.kind == .eof then cutReply pos answer
    else .fail (.syntaxError t.span.start)

theorem eval_requiredProperty {r : Rule} (a : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (requiredProperty a) =
      requiredPropertyReply src ctx pos (Doc.eval src.entry src.bytes call ctx pos a) := by
  rw [requiredProperty, Doc.eval, Doc.eval, Doc.eval, Doc.eval, requiredPropertyReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hw : (propertyWord t || t.kind == .eof) = true
    · simp only [ite_eq_left hw, Doc.eval_cut]
      cases cutReply pos (Doc.eval src.entry src.bytes call ctx pos a) <;> rfl
    · simp only [ite_eq_right hw]

def metaTail (src : Input) (call : Call Value) (ctx : Context) (pos : Nat) (label : String)
    (key : TokenKind) (hk : key ∈ [TokenKind.kwNew, .kwImport]) (first : Token) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
  | .error d => .fail (.lexical d)
  | .ok dot =>
    if dot.kind = .dot then
      metaFinish ctx pos label key hk first dot (requiredPropertyReply src ctx dot.span.stop
        (call .identifier_or_keyword ctx dot.span.stop))
    else .fail .miss

def metaPropertyReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error err => .fail (.lexical err)
  | .ok first =>
    if first.kind = .kwNew then
      metaTail src (Read.run grammar src d) ctx pos "new" .kwNew (by decide) first
    else if first.kind = .kwImport then
      metaTail src (Read.run grammar src d) ctx pos "import" .kwImport (by decide) first
    else .fail .miss

private def prependToken {α : Type} (t : Token) : Reply α → Reply (Token × α)
  | .fail reason => .fail reason
  | .hit x stop tr => .hit (t, x) stop ⟨t :: tr.tokens, tr.marks⟩

private theorem eval_prepend {r : Rule} {α : Type} (k : TokenKind) (a : Body r α)
    (ne : k ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (.seq (tok k) a) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if t.kind = k then prependToken t (Doc.eval src.entry src.bytes call ctx t.span.stop a)
        else .fail .miss := by
  rw [Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = k
    · have hne : t.kind ≠ .eof := fun eq => ne (h.symm.trans eq)
      simp only [ite_eq_left (And.intro h hne), ite_eq_left h]
      cases Doc.eval src.entry src.bytes call ctx t.span.stop a <;> rfl
    · simp [h]

private theorem eval_metaArm (label : Alternative .meta_property) (key : TokenKind)
    (hk : key ∈ [TokenKind.kwNew, .kwImport]) (active : enabled .meta_property label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (.tag label (.mapWithContext
        (fun c (first, _, name) => Node.inContext c ⟨first.span.start, name.span.stop⟩
          .metaProperty (.token key hk (.child name .nil)))
        (.seq (tok key) (.seq (tok .dot) (requiredProperty (.ref .identifier_or_keyword)))))) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error d => .fail (.lexical d)
      | .ok first =>
        if first.kind = key then metaTail src call ctx pos label.val key hk first
        else .fail .miss := by
  have ne : key ≠ .eof := by
    intro eq
    subst key
    simp at hk
  rw [Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, eval_prepend (src := src) key _ ne]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    by_cases matchesKey : first.kind = key
    · simp only [ite_eq_left matchesKey]
      rw [eval_prepend (src := src) .dot _ (by decide), metaTail]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
      | error => rfl
      | ok dot =>
        by_cases hd : dot.kind = .dot
        · simp only [ite_eq_left hd, eval_requiredProperty (src := src), Doc.eval_ref]
          cases requiredPropertyReply src ctx dot.span.stop
            (call .identifier_or_keyword ctx dot.span.stop) <;> rfl
        · simp only [ite_eq_right hd] <;> rfl
    · simp only [ite_eq_right matchesKey] <;> rfl

private theorem retry_miss (answer : Reply Node) : choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem run_meta_property (d : Nat) :
    Read.run grammar src (d + 1) .meta_property ctx pos = metaPropertyReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos metaProperty = _
  rw [metaProperty, Doc.eval_choice]
  refine (congr (congrArg (@choiceReply Node)
    (eval_metaArm (src := src) (call := Read.run grammar src d) (ctx := ctx) (pos := pos)
      ⟨"new", by decide⟩ .kwNew (by decide) rfl))
    (eval_metaArm (src := src) (call := Read.run grammar src d) (ctx := ctx) (pos := pos)
      ⟨"import", by decide⟩ .kwImport (by decide) rfl)).trans ?_
  unfold metaPropertyReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .kwNew
    · simp [h, retry_miss]
    · simp only [ite_eq_right h]
      rfl

theorem requiredProperty_committed (answer : Reply Node) :
    requiredPropertyReply src ctx pos answer ≠ .fail .miss := by
  unfold requiredPropertyReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp
  | ok t =>
    dsimp only
    split
    · cases answer with
      | fail reason => cases reason <;> simp [cutReply]
      | hit => simp [cutReply]
    · simp

theorem requiredProperty_hit {answer : Reply Node} {name : Node} {stop : Nat} {tr : Derivation}
    (h : requiredPropertyReply src ctx pos answer = .hit name stop tr) :
    answer = .hit name stop tr := by
  unfold requiredPropertyReply at h
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rw [hs] at h
  case error => contradiction
  case ok t =>
    dsimp only at h
    split at h
    · cases answer with
      | fail reason => cases reason <;> simp [cutReply] at h
      | hit => exact h
    · contradiction

theorem identifier_or_keyword_progress {depth stop : Nat} {n : Node} {tr : Derivation}
    (hit : Read.run grammar src depth .identifier_or_keyword ctx pos = .hit n stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  cases depth with
  | zero => contradiction
  | succ d =>
    rw [run_identifier_or_keyword, identifierOrKeywordReply] at hit
    cases d with
    | zero => contradiction
    | succ d =>
      rw [run_property_identifier] at hit
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | error => rw [hs] at hit; contradiction
      | ok t =>
        rw [hs] at hit
        have good := scan_progress (src := src) (mode := ctx.mode) (goal := .normal)
          (pos := pos) (t := t) hs
        by_cases word : NameRole.property.accepts t.kind = true
        · simp only [nameReply, ite_eq_left word, markReply, choiceReply] at hit
          cases hit
          exact good (NameRole.accepts_ne_eof word)
        · simp only [nameReply, ite_eq_right word, markReply, choiceReply, Leaf.read] at hit
          split at hit
          next hk =>
            unfold Leaf.hit at hit
            cases hit
            exact good (by rw [hk]; decide)
          · contradiction

end Spec.TypeScript.Full.Read
