import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

def hashIdentifier : Leaf .identifier_or_keyword :=
  ⟨⟨"hash", by decide⟩, .privateIdentifier, .identifier, fun _ => .derived .nil⟩

def identifierOrKeywordReply (src : Source) (ctx : Context) (pos : Nat) (property : Reply Node) :
    Reply Node :=
  choiceReply (markReply .identifier_or_keyword "name" pos property)
    (hashIdentifier.read ctx pos (scan src pos .normal ctx.mode))

theorem run_identifier_or_keyword (d : Nat) :
    run grammar src (d + 1) .identifier_or_keyword ctx pos =
      identifierOrKeywordReply src ctx pos (run grammar src d .property_identifier ctx pos) := by
  change eval (owner := .identifier_or_keyword) src (run grammar src d) ctx pos
    (.choice (.tag ⟨"name", by decide⟩ (.ref .property_identifier))
      (hashIdentifier.form .normal)) = _
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref,
    eval_leaf .normal (leaf := hashIdentifier) ⟨rfl, by decide⟩, identifierOrKeywordReply]

def requiredPropertyReply (src : Source) (ctx : Context) (pos : Nat) (answer : Reply Node) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error d => .fail (.lexical d)
  | .ok t =>
    if propertyWord t || t.kind == .eof then cutReply pos answer
    else .fail (.syntaxError t.span.start)

theorem eval_requiredProperty {r : Rule} (a : Body r Node) :
    eval src call ctx pos (requiredProperty a) =
      requiredPropertyReply src ctx pos (eval src call ctx pos a) := by
  rw [requiredProperty, eval, eval, eval, eval, requiredPropertyReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hw : (propertyWord t || t.kind == .eof) = true
    · simp only [ite_eq_left hw, eval_cut]
      cases cutReply pos (eval src call ctx pos a) <;> rfl
    · simp only [ite_eq_right hw]

def metaFinish (ctx : Context) (pos : Nat) (label : String) (key : TokenKind)
    (hk : key ∈ [TokenKind.kwNew, .kwImport]) (first dot : Token) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop tr =>
    .hit (Node.inContext ctx ⟨first.span.start, name.span.stop⟩ .metaProperty
      (.token key hk (.child name .nil))) stop
      ⟨first :: dot :: tr.tokens, ⟨.meta_property, label, pos, stop⟩ :: tr.marks⟩

def metaTail (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) (label : String)
    (key : TokenKind) (hk : key ∈ [TokenKind.kwNew, .kwImport]) (first : Token) : Reply Node :=
  match scan src first.span.stop .normal ctx.mode with
  | .error d => .fail (.lexical d)
  | .ok dot =>
    if dot.kind = .dot then
      metaFinish ctx pos label key hk first dot (requiredPropertyReply src ctx dot.span.stop
        (call .identifier_or_keyword ctx dot.span.stop))
    else .fail .miss

def metaPropertyReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error err => .fail (.lexical err)
  | .ok first =>
    if first.kind = .kwNew then
      metaTail src (run grammar src d) ctx pos "new" .kwNew (by decide) first
    else if first.kind = .kwImport then
      metaTail src (run grammar src d) ctx pos "import" .kwImport (by decide) first
    else .fail .miss

private def prependToken {α : Type} (t : Token) : Reply α → Reply (Token × α)
  | .fail reason => .fail reason
  | .hit x stop tr => .hit (t, x) stop ⟨t :: tr.tokens, tr.marks⟩

private theorem eval_prepend {r : Rule} {α : Type} (k : TokenKind) (a : Body r α)
    (ne : k ≠ .eof) :
    eval src call ctx pos (.seq (tok k) a) =
      match scan src pos .normal ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if t.kind = k then prependToken t (eval src call ctx t.span.stop a)
        else .fail .miss := by
  rw [eval, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = k
    · have hne : t.kind ≠ .eof := fun eq => ne (h.symm.trans eq)
      simp only [ite_eq_left (And.intro h hne), ite_eq_left h]
      cases eval src call ctx t.span.stop a <;> rfl
    · simp [h]

private theorem eval_metaArm (label : Alternative .meta_property) (key : TokenKind)
    (hk : key ∈ [TokenKind.kwNew, .kwImport]) (active : enabled .meta_property label ctx = true) :
    eval src call ctx pos (.tag label (.mapWithContext
        (fun c (first, _, name) => Node.inContext c ⟨first.span.start, name.span.stop⟩
          .metaProperty (.token key hk (.child name .nil)))
        (.seq (tok key) (.seq (tok .dot) (requiredProperty (.ref .identifier_or_keyword)))))) =
      match scan src pos .normal ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok first =>
        if first.kind = key then metaTail src call ctx pos label.val key hk first
        else .fail .miss := by
  have ne : key ≠ .eof := by
    intro eq
    subst key
    simp at hk
  rw [eval_tag, ite_eq_left active, eval_mapWithContext, eval_prepend key _ ne]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    by_cases matchesKey : first.kind = key
    · simp only [ite_eq_left matchesKey]
      rw [eval_prepend .dot _ (by decide), metaTail]
      cases scan src first.span.stop .normal ctx.mode with
      | error => rfl
      | ok dot =>
        by_cases hd : dot.kind = .dot
        · simp only [ite_eq_left hd, eval_requiredProperty, eval_ref]
          cases requiredPropertyReply src ctx dot.span.stop
            (call .identifier_or_keyword ctx dot.span.stop) <;> rfl
        · simp only [ite_eq_right hd] <;> rfl
    · simp only [ite_eq_right matchesKey] <;> rfl

private theorem retry_miss (answer : Reply Node) : choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem run_meta_property (d : Nat) :
    run grammar src (d + 1) .meta_property ctx pos = metaPropertyReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos metaProperty = _
  rw [metaProperty, eval_choice]
  refine (congr (congrArg (@choiceReply Node)
    (eval_metaArm (src := src) (call := run grammar src d) (ctx := ctx) (pos := pos)
      ⟨"new", by decide⟩ .kwNew (by decide) rfl))
    (eval_metaArm (src := src) (call := run grammar src d) (ctx := ctx) (pos := pos)
      ⟨"import", by decide⟩ .kwImport (by decide) rfl)).trans ?_
  unfold metaPropertyReply
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .kwNew
    · simp [h, retry_miss]
    · simp only [ite_eq_right h]
      rfl

theorem requiredProperty_committed (answer : Reply Node) :
    requiredPropertyReply src ctx pos answer ≠ .fail .miss := by
  unfold requiredPropertyReply
  cases scan src pos .normal ctx.mode with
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
  cases hs : scan src pos .normal ctx.mode <;> rw [hs] at h
  case error => contradiction
  case ok t =>
    dsimp only at h
    split at h
    · cases answer with
      | fail reason => cases reason <;> simp [cutReply] at h
      | hit => exact h
    · contradiction

end Spec.TypeScript.Full
