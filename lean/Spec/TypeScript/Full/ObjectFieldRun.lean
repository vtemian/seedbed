import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ObjectHeadRun

namespace Spec.TypeScript.Full

open Initial

structure ObjectField where
  start : Nat
  mods : Option (Items Node)
  key : Node
  question : Option Node
  bang : Option Node

def ObjectField.build (f : ObjectField) (ctx : Context) (stop : Nat)
    (value : Node) (equal : Option Node) : Node :=
  match equal with
  | none => Node.inContext ctx ⟨f.start, value.span.stop⟩ .propertyAssignment
    (.optionalMany f.mods (.child f.key (.optional f.question (.optional f.bang (.child value .nil)))))
  | some e => Node.inContext ctx ⟨f.start, stop⟩ .shorthandPropertyAssignment
    (.optionalMany f.mods (.child f.key (.optional f.question (.optional f.bang
      (.optional (some e) (.optional (some value) .nil))))))

def ObjectField.bare (f : ObjectField) (ctx : Context) (stop : Nat) : Node :=
  Node.inContext ctx ⟨f.start, stop⟩ .shorthandPropertyAssignment
    (.optionalMany f.mods (.child f.key (.optional f.question (.optional f.bang
      (.optional none (.optional none .nil))))))

def dataValue (ctx : Context) (pos : Nat) (call : Call Value) (field : ObjectField)
    (equal : Option Node) : Reply Node :=
  bindReply (cutReply pos (call .assignment_expression
    ((ctx.enter .allowIn).enter .freshAssignment) pos)) fun v p => .hit (field.build ctx p v equal) p {}

def dataNamed (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (start : Nat) (mods : Option (Items Node)) (p : Nat) (first : Derivation) : Reply Node :=
  markReply .property "assignment" pos (prependReply first
    (bindReply (call .property_name ctx p) fun key q =>
      bindReply (objectMarks src ctx q true) fun marks m =>
        bindReply (cutReply m (importToken src ctx m .colon)) fun _ v =>
          dataValue ctx v call ⟨start, mods, key, marks.1, marks.2⟩ none))

def dataTail (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (field : ObjectField) (p : Nat) (first : Derivation) (named : Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .equal then
      markReply .property "default" pos (prependReply (first.append {tokens := [t]})
        (dataValue ctx t.span.stop call field
          (some (Node.inContext ctx t.span .equalsToken .nil))))
    else if t.kind = .colon then named
    else markReply .property "shorthand" pos (.hit (field.bare ctx p) p first)

def dataAfterMods (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (start : Nat) (mods : Option (Items Node)) (p : Nat) (first : Derivation) : Reply Node :=
  let named := dataNamed src ctx pos call start mods p first
  match call .identifier_reference ctx p with
  | .fail .miss => named
  | .fail why => .fail why
  | .hit key q tr =>
    match objectMarks src ctx q true with
    | .fail why => .fail why
    | .hit marks m trail =>
      dataTail src ctx pos call ⟨start, mods, key, marks.1, marks.2⟩ m
        (first.append (tr.append trail)) named

def dataReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match objectMods src ctx pos d extra with
    | .fail why => .fail why
    | .hit mods p tr =>
      dataAfterMods src ctx pos (Read.run (incremental extra) src d) t.span.start mods p tr

abbrev DataKey := Token × Option (Items Node) × Node × Option Node × Option Node

def dataKey (ident : Body .property Node) : Body .property DataKey :=
  .seq (.peek .normal) (.seq (opt modifierGroups) (.seq ident
    (.seq (opt (tokenNode .question .questionToken .nil)) (opt (tokenNode .bang .exclamationToken .nil)))))

def dataOperand : Body .property Node :=
  .cut (.within .allowIn (.within .freshAssignment (.ref .assignment_expression)))

def dataDefault : Body .property Node :=
  .tag ⟨"default", by decide⟩ (.mapWithContext (fun ctx ((first, mods, key, q, b), init, stop) =>
    Node.inContext ctx ⟨first.span.start, stop⟩ .shorthandPropertyAssignment
      (.optionalMany mods (.child key (.optional q (.optional b
        (.optional (init.map Prod.fst) (.optional (init.map Prod.snd) .nil)))))))
    (.seq (dataKey (.ref .identifier_reference))
      (.seq (.map some (.seq (tokenNode .equal .equalsToken .nil) dataOperand)) .here)))

def dataShort : Body .property Node :=
  .tag ⟨"shorthand", by decide⟩ (.mapWithContext (fun ctx ((first, mods, key, q, b), init, stop) =>
    Node.inContext ctx ⟨first.span.start, stop⟩ .shorthandPropertyAssignment
      (.optionalMany mods (.child key (.optional q (.optional b
        (.optional (init.map Prod.fst) (.optional (init.map Prod.snd) .nil)))))))
    (.seq (dataKey (.ref .identifier_reference)) (.seq (.map (fun _ => (none : Option (Node × Node)))
      (.negative (tok .colon))) .here)))

def dataAssign : Body .property Node :=
  .tag ⟨"assignment", by decide⟩ (.mapWithContext (fun ctx ((first, mods, key, q, b), _, value) =>
    Node.inContext ctx ⟨first.span.start, value.span.stop⟩ .propertyAssignment
      (.optionalMany mods (.child key (.optional q (.optional b (.child value .nil))))))
    (.seq (dataKey (.ref .property_name)) (.seq (.cut (tok .colon)) dataOperand)))

def dataPart : Body .property Node := .choice dataDefault (.choice dataShort dataAssign)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem objectMarks_committed {enable : Bool} : objectMarks src ctx pos enable ≠ .fail .miss := by
  have keep : ∀ p : Nat, objectBang src ctx p enable ≠ .fail .miss := by
    intro p
    unfold objectBang
    split
    · simp
    split <;> simp
  unfold objectMarks objectQuestion
  split
  · simp [bindReply]
  split <;> rw [import_bind_hit] <;> intro miss
  all_goals
    generalize hp : objectBang _ _ _ _ = a at miss
    cases a with
    | fail why => cases why <;> first | exact keep _ hp | cases miss
    | hit => cases miss

theorem eval_objectMods :
    Doc.eval (owner := .property) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (opt modifierGroups) =
      objectMods src ctx pos d extra := by
  rw [Doc.eval_opt, eval_modifierGroups (src := src)]
  rfl

theorem eval_objectMarks :
    Doc.eval (owner := .property) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (.seq (opt (tokenNode .question .questionToken .nil))
        (opt (tokenNode .bang .exclamationToken .nil))) =
      objectMarks src ctx pos true := by
  rw [Doc.eval_seq, eval_objectQuestion (src := src)]
  simp only [eval_objectBang (src := src), objectMarks]

end Spec.TypeScript.Full
