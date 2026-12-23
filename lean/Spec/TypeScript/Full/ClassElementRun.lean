import Spec.TypeScript.Full.TypeMemberRun
import Spec.TypeScript.Full.ClassConstructorRun
import Spec.TypeScript.Full.ClassFieldRun
import Spec.TypeScript.Full.ClassStaticRun
import Spec.TypeScript.Full.MethodRun

namespace Spec.TypeScript.Full

open Initial

def modifiedClassElement (mods : Option (Items Node)) : Reply Node → Reply Node
  | .fail why => .fail why
  | .hit n q tr => .hit (match mods with
    | none => n
    | some xs => applyClassModifiers xs n) q tr

def classFieldCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  if ctx.flags.classMember.any (·.accessor) then
    markReply .class_element "accessor" pos (call .auto_accessor (ctx.enter .classNamed) pos)
  else markReply .class_element "property" pos (call .property_declaration (ctx.enter .classNamed) pos)

def classMethodCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .class_element "method" pos
    (call .method_declaration (ctx.enter .classNamed) pos)) (classFieldCase ctx call pos)

def classIndexCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .class_element "index" pos
    (call .index_signature ctx pos)) (classMethodCase ctx call pos)

def classConstructorCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .class_element "constructor" pos
    (call .constructor_declaration ctx pos)) (classIndexCase ctx call pos)

def classSetterCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .class_element "setter" pos
    (call .set_accessor ctx pos)) (classConstructorCase ctx call pos)

def classGetterCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .class_element "getter" pos
    (call .get_accessor ctx pos)) (classSetterCase ctx call pos)

def classStaticCase (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .class_element "static_block" pos
    (call .static_block ctx pos)) (classGetterCase ctx call pos)

def classModifiersReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :=
  optReply pos (markReply .class_element "modifiers" pos
    (modifierGroupsReply src d extra (ctx.enter .classModifiers) pos))

def classElementStart (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :=
  bindReply (classModifiersReply src ctx pos d extra) fun mods q =>
    modifiedClassElement mods (classStaticCase (ctx.enter (classMemberScope mods))
      (run (incremental extra) src d) q)

def classElementReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :=
  choiceReply (markReply .class_element "empty" pos
    (run (incremental extra) src d .semicolon_element ctx pos))
    (classElementStart src ctx pos d extra)

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem eval_classElementBody :
    eval src call ctx pos classElementBody = classStaticCase ctx call pos := by
  simp only [classElementBody, List.foldr_cons, List.foldr_nil, eval_choice, eval_tag, eval_ref,
    classStaticCase, classGetterCase, classSetterCase, classConstructorCase, classIndexCase,
    classMethodCase, classFieldCase, eval_within]
  cases ha : ctx.flags.classMember.any (·.accessor)
  · cases call .property_declaration (ctx.enter .classNamed) pos <;>
      simp only [eval, ha] <;> rfl
  · cases call .auto_accessor (ctx.enter .classNamed) pos with
    | fail why => cases why <;> simp only [eval, ha] <;> rfl
    | hit => simp only [eval, ha]; rfl

theorem run_incremental_class_element (d : Nat) (on : extra .class_element = true) :
    run (incremental extra) src (d + 1) .class_element ctx pos =
      classElementReply src ctx pos d extra := by
  rw [run, incremental_step (body := classElement) on rfl]
  let read := run (incremental extra) src d
  change eval src read ctx pos classElement = _
  rw [classElement, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval, eval, eval_opt,
    eval_tag, ite_eq_left (by rfl), eval_within, eval_modifierGroups, classElementReply,
    classElementStart, classModifiersReply]
  simp only [eval_classElementBody]
  cases optReply pos (markReply .class_element "modifiers" pos
      (modifierGroupsReply src d extra (ctx.enter .classModifiers) pos)) with
  | fail => rfl
  | hit mods q =>
    simp only [bindReply]
    cases classStaticCase (ctx.enter (classMemberScope mods)) read q <;> rfl

end Spec.TypeScript.Full
