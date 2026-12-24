import Spec.TypeScript.JSDocRead

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α β : Type} (entry : Option Nat)

theorem shape_within (scope : Scope) (a : Form Out r α) :
    (Form.within scope a).inJSDoc entry =
      .within scope (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_seq (a : Form Out r α) (b : Form Out r β) :
    (Form.seq a b).inJSDoc entry =
      .seq (a.inJSDoc entry) (b.inJSDoc entry) := by cases entry <;> rfl

theorem shape_scopedSeq (scope : α → Scope) (a : Form Out r α) (b : Form Out r β) :
    (Form.scopedSeq scope a b).inJSDoc entry =
      .scopedSeq scope (a.inJSDoc entry) (b.inJSDoc entry) := by cases entry <;> rfl

theorem shape_suffix (allow : Context → α → Bool) (a : Form Out r α) (b : Form Out r β) :
    (Form.suffix allow a b).inJSDoc entry =
      .suffix allow (a.inJSDoc entry) (b.inJSDoc entry) := by cases entry <;> rfl

theorem shape_map (f : α → β) (a : Form Out r α) :
    (Form.map f a).inJSDoc entry =
      .map f (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_tag (label : Alternative r) (a : Form Out r α) :
    (Form.tag label a).inJSDoc entry =
      .tag label (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_guard (f : Context → α → Bool) (a : Form Out r α) :
    (Form.guard f a).inJSDoc entry =
      .guard f (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_validate (f : Context → α → Option Nat) (a : Form Out r α) :
    (Form.validate f a).inJSDoc entry =
      .validate f (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_choice (a b : Form Out r α) :
    (Form.choice a b).inJSDoc entry =
      .choice (a.inJSDoc entry) (b.inJSDoc entry) := by cases entry <;> rfl

theorem shape_look (a : Form Out r α) :
    (Form.look a).inJSDoc entry =
      .look (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_observe (a : Form Out r α) :
    (Form.observe a).inJSDoc entry =
      .observe (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_attempt (a : Form Out r α) :
    (Form.attempt a).inJSDoc entry =
      .attempt (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_cut (a : Form Out r α) :
    (Form.cut a).inJSDoc entry =
      .cut (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_many (a : Form Out r α) :
    (Form.many a).inJSDoc entry =
      .many (a.inJSDoc entry) := by cases entry <;> rfl

theorem shape_through (done : α → Bool) (a : Form Out r α) :
    (Form.through done a).inJSDoc entry =
      .through done (a.inJSDoc entry) := by cases entry <;> rfl

end Spec.TypeScript.Initial.Doc
