import Spec.TypeScript.Full.MetaEval
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

def moduleExportString : Leaf .module_export_name :=
  stringLeaf ⟨"string", by decide⟩

def moduleExportNameReply (src : Source) (ctx : Context) (pos : Nat) (name : Reply Node) :
    Reply Node :=
  choiceReply (markReply .module_export_name "name" pos name)
    (moduleExportString.read ctx pos (scan src pos .normal ctx.mode))

theorem run_module_export_name (d : Nat) :
    run grammar src (d + 1) .module_export_name ctx pos =
      moduleExportNameReply src ctx pos (run grammar src d .identifier_or_keyword ctx pos) := by
  change eval (owner := .module_export_name) src (run grammar src d) ctx pos
    (.choice (.tag ⟨"name", by decide⟩ (.ref .identifier_or_keyword))
      (moduleExportString.form .normal)) = _
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref,
    eval_leaf .normal (leaf := moduleExportString) ⟨rfl, by decide⟩, moduleExportNameReply]

def singleParameterReply (ctx : Context) (pos : Nat) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop tr =>
    .hit (Node.parameter ctx none name none none none name.span.stop) stop
      { tr with marks := ⟨.single_parameter, "identifier", pos, stop⟩ :: tr.marks }

theorem run_single_parameter (d : Nat) :
    run grammar src (d + 1) .single_parameter ctx pos =
      singleParameterReply ctx pos (run grammar src d .identifier_reference ctx pos) := by
  change eval src (run grammar src d) ctx pos singleParameter = _
  rw [singleParameter, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval_ref]
  cases run grammar src d .identifier_reference ctx pos <;> rfl

def dotFinish (owner : Rule) (pos : Nat) (dot : Token) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop tr =>
    .hit name stop ⟨dot :: tr.tokens, ⟨owner, "dot", pos, stop⟩ :: tr.marks⟩

def namespaceSegmentReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok dot =>
    if dot.kind = .dot then
      dotFinish .namespace_segment pos dot (requiredPropertyReply src ctx dot.span.stop
        (run grammar src d .identifier_or_keyword ctx dot.span.stop))
    else .fail .miss

theorem run_namespace_segment (d : Nat) :
    run grammar src (d + 1) .namespace_segment ctx pos = namespaceSegmentReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos namespaceSegment = _
  simp only [namespaceSegment, tok, eval, namespaceSegmentReply,
    show enabled .namespace_segment ⟨"dot", by decide⟩ ctx = true by rfl, ↓reduceIte]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    · have hdot : dot.kind = .dot ∧ dot.kind ≠ .eof := ⟨hd, by rw [hd]; decide⟩
      simp only [ite_eq_left hdot, ite_eq_left hd, requiredPropertyReply]
      cases scan src dot.span.stop .normal ctx.mode with
      | error => rfl
      | ok word =>
        have comm : (word.kind == .eof || propertyWord word) =
            (propertyWord word || word.kind == .eof) := Bool.or_comm _ _
        simp only [comm]
        cases (propertyWord word || word.kind == .eof)
        · rfl
        · simp only [↓reduceIte, cutReply]
          cases run grammar src d .identifier_or_keyword ctx dot.span.stop with
          | fail reason => cases reason <;> rfl
          | hit => rfl
    · simp [hd]

def propertyHit (ctx : Context) (pos : Nat) (t : Token) : Reply Node :=
  if t.kind = .privateIdentifier then
    .hit (Node.inContext ctx t.span .privateIdentifier (.derived .nil)) t.span.stop
      ⟨[t], [⟨.property_access, "private", pos, t.span.stop⟩, ⟨.private_name, "hash", pos, t.span.stop⟩]⟩
  else
    .hit (Node.inContext ctx t.span .identifier (.derived .nil)) t.span.stop
      ⟨[t], [⟨.property_access, "name", pos, t.span.stop⟩,
        ⟨.property_identifier, "name", pos, t.span.stop⟩]⟩

def propertyLook (src : Source) (ctx : Context) (t : Token) (stop : Nat) (hit : Reply Node) :
    Reply Node :=
  if t.precedingLineBreak then
    match scan src stop .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok next => if !next.precedingLineBreak && propertyWord next then .fail .miss else hit
  else hit

def propertyAccessReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if d = 0 then .fail .exhausted
    else if propertyWord t then propertyLook src ctx t t.span.stop (propertyHit ctx pos t)
    else .fail .miss

private def propertyPartReply (src : Source) (ctx : Context) (pos : Nat) (t : Token) (label : String) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit n stop tr =>
    propertyLook src ctx t stop (markReply .property_access label pos (.hit n stop tr))

private theorem eval_property_part {part : Body .property_access Node} {t : Token}
    (label : Alternative .property_access) (ha : enabled _ label ctx = true)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (propertyPart label part) =
      propertyPartReply src ctx pos t label.val (eval src call ctx pos part) := by
  cases hn : eval src call ctx pos part with
  | fail => simp [propertyPart, eval, ha, hs, hn, propertyPartReply]
  | hit name stop tr =>
    cases ht : scan src stop .normal ctx.mode with
    | error =>
      cases hb : t.precedingLineBreak <;>
        simp [propertyPart, eval, ha, hs, hn, ht, hb, propertyPartReply, propertyLook,
          markReply, Derivation.append]
    | ok next =>
      rw [propertyPart_result label ha hs hn ht]
      cases hb : t.precedingLineBreak <;> simp [propertyPartReply, propertyLook, hb, ht, markReply]

private theorem property_retry (answer : Reply Node) : choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem run_property_access (d : Nat) :
    run grammar src (d + 1) .property_access ctx pos = propertyAccessReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos propertyAccess = _
  have hp : enabled .property_access ⟨"private", by decide⟩ ctx = true := rfl
  have hn : enabled .property_access ⟨"name", by decide⟩ ctx = true := rfl
  rw [propertyAccess, eval_choice, propertyAccessReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [propertyPart, eval, hp, hs, choiceReply]
  | ok t =>
    rw [eval_property_part _ hp hs, eval_property_part _ hn hs, eval_ref, eval_ref]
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

end Spec.TypeScript.Full
