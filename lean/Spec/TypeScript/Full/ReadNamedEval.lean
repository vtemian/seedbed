import Spec.TypeScript.Full.ReadMeta
import Spec.TypeScript.Full.NamedEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

def moduleExportNameReply (src : Input) (ctx : Context) (pos : Nat) (name : Reply Node) :
    Reply Node :=
  choiceReply (markReply .module_export_name "name" pos name)
    (moduleExportString.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal))

theorem run_module_export_name (d : Nat) :
    Read.run grammar src (d + 1) .module_export_name ctx pos =
      moduleExportNameReply src ctx pos (Read.run grammar src d .identifier_or_keyword ctx pos) := by
  change Doc.eval (owner := .module_export_name) src.entry src.bytes (Read.run grammar src d) ctx pos
    (.choice (.tag ⟨"name", by decide⟩ (.ref .identifier_or_keyword))
      (moduleExportString.form .normal)) = _
  rw [Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    eval_leaf (src := src) .normal (leaf := moduleExportString) ⟨rfl, by decide⟩, moduleExportNameReply]

theorem run_single_parameter (d : Nat) :
    Read.run grammar src (d + 1) .single_parameter ctx pos =
      singleParameterReply ctx pos (Read.run grammar src d .identifier_reference ctx pos) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos singleParameter = _
  rw [singleParameter, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval_ref]
  cases Read.run grammar src d .identifier_reference ctx pos <;> rfl

def namespaceSegmentReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok dot =>
    if dot.kind = .dot then
      dotFinish .namespace_segment pos dot (requiredPropertyReply src ctx dot.span.stop
        (Read.run grammar src d .identifier_or_keyword ctx dot.span.stop))
    else .fail .miss

theorem run_namespace_segment (d : Nat) :
    Read.run grammar src (d + 1) .namespace_segment ctx pos = namespaceSegmentReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namespaceSegment = _
  simp only [namespaceSegment, tok, Doc.eval, namespaceSegmentReply,
    show enabled .namespace_segment ⟨"dot", by decide⟩ ctx = true by rfl, ↓reduceIte]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    · have hdot : dot.kind = .dot ∧ dot.kind ≠ .eof := ⟨hd, by rw [hd]; decide⟩
      simp only [ite_eq_left hdot, ite_eq_left hd, requiredPropertyReply]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
      | error => rfl
      | ok word =>
        have comm : (word.kind == .eof || propertyWord word) =
            (propertyWord word || word.kind == .eof) := Bool.or_comm _ _
        simp only [comm]
        cases (propertyWord word || word.kind == .eof)
        · rfl
        · simp only [↓reduceIte, cutReply]
          cases Read.run grammar src d .identifier_or_keyword ctx dot.span.stop with
          | fail reason => cases reason <;> rfl
          | hit => rfl
    · simp [hd]

def propertyLook (src : Input) (ctx : Context) (t : Token) (stop : Nat) (hit : Reply Node) :
    Reply Node :=
  if t.precedingLineBreak then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | .error e => .fail (.lexical e)
    | .ok next => if !next.precedingLineBreak && propertyWord next then .fail .miss else hit
  else hit

def propertyAccessReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if d = 0 then .fail .exhausted
    else if propertyWord t then propertyLook src ctx t t.span.stop (propertyHit ctx pos t)
    else .fail .miss

private def propertyPartReply (src : Input) (ctx : Context) (pos : Nat) (t : Token) (label : String) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit n stop tr =>
    propertyLook src ctx t stop (markReply .property_access label pos (.hit n stop tr))

private theorem propertyPart_result {part : Body .property_access Node} {name : Node} {t next : Token}
    {stop : Nat} {tr : Derivation}
    (label : Alternative .property_access) (ha : enabled _ label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hn : Doc.eval src.entry src.bytes call ctx pos part = .hit name stop tr)
    (ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok next) :
    Doc.eval src.entry src.bytes call ctx pos (propertyPart label part) =
      if t.precedingLineBreak && !next.precedingLineBreak && propertyWord next then .fail .miss
      else .hit name stop { tr with marks := ⟨.property_access, label.val, pos, stop⟩ :: tr.marks } := by
  cases hb : t.precedingLineBreak <;> simp [propertyPart, Doc.eval, ha, hs, hn, ht, hb, Derivation.append]
  cases next.precedingLineBreak <;> cases propertyWord next <;> rfl

private theorem eval_property_part {part : Body .property_access Node} {t : Token}
    (label : Alternative .property_access) (ha : enabled _ label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (propertyPart label part) =
      propertyPartReply src ctx pos t label.val (Doc.eval src.entry src.bytes call ctx pos part) := by
  cases hn : Doc.eval src.entry src.bytes call ctx pos part with
  | fail => simp [propertyPart, Doc.eval, ha, hs, hn, propertyPartReply]
  | hit name stop tr =>
    cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | error =>
      cases hb : t.precedingLineBreak <;>
        simp [propertyPart, Doc.eval, ha, hs, hn, ht, hb, propertyPartReply, propertyLook,
          markReply, Derivation.append]
    | ok next =>
      rw [propertyPart_result (src := src) label ha hs hn ht]
      cases hb : t.precedingLineBreak <;> simp [propertyPartReply, propertyLook, hb, ht, markReply]

private theorem property_retry (answer : Reply Node) : choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem run_property_access (d : Nat) :
    Read.run grammar src (d + 1) .property_access ctx pos = propertyAccessReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos propertyAccess = _
  have hp : enabled .property_access ⟨"private", by decide⟩ ctx = true := rfl
  have hn : enabled .property_access ⟨"name", by decide⟩ ctx = true := rfl
  rw [propertyAccess, Doc.eval_choice, propertyAccessReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [propertyPart, Doc.eval, hp, hs, choiceReply]
  | ok t =>
    rw [eval_property_part (src := src) _ hp hs, eval_property_part (src := src) _ hn hs,
      Doc.eval_ref, Doc.eval_ref]
    cases d with
    | zero => rfl
    | succ d =>
      rw [run_private_name, run_property_identifier, hs]
      by_cases hk : t.kind = .privateIdentifier
      · have reject : NameRole.property.accepts .privateIdentifier = false := by decide +kernel
        simp [Leaf.read, privateLeaf, nameReply, hk, reject, propertyPartReply, propertyHit,
          propertyWord, Leaf.hit, markReply, property_retry]
      · cases hw : NameRole.property.accepts t.kind <;>
          simp [Leaf.read, privateLeaf, nameReply, hk, hw, propertyPartReply, propertyHit,
            propertyWord, choiceReply, markReply]

end Spec.TypeScript.Full.Read
