import Proofs.TypeScript.Parser.DriverCommaOwner
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

def child (head : Head) : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩

private theorem request_eq (o : Owner) (head : Head) :
    request o head = ok (.Call (.Node o.item) (child head) (.Comma o head)) := by
  cases o with
  | Index => rfl
  | Heritage _ => rfl
  | Attributes _ _ => rfl
  | Declarations _ => rfl
  | Properties => rfl
  | Enclosed p => cases p <;> rfl

theorem next_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (o : Owner) (head : Head)
    (ctx : Initial.Context) (depth : Nat) (hm : ctx.mode = specMode mode) :
    next src mode o head ⦃ k =>
      let a := o.read src ctx depth head.items.span.stop.val
      (k = .Call (.Node o.item) (child head) (.Comma o head) ∧
        a = nodeRun src.spec depth o.item ctx head.items.span.stop.val) ∨
      (∃ e, k = .Done (.Err (.Parse (.Lexical e))) ∧ a = .fail (.lexical (specLexError e))) ∨
      (∃ p : Usize, k = .Done (.Err (.Parse (.SyntaxError p))) ∧
        a = .fail (.syntaxError p.val)) ⦄ := by
  cases o with
  | Index =>
    simp only [next, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, request_eq, WP.spec_ok]
    exact .inl (by constructor <;> trivial)
  | Heritage _ =>
    simp only [next, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, request_eq, WP.spec_ok]
    exact .inl (by constructor <;> trivial)
  | Attributes _ _ | Declarations _ =>
    simp only [next, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, request_eq, WP.spec_ok]
    exact .inl (by constructor <;> trivial)
  | Enclosed p =>
    simp only [next, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, request_eq, WP.spec_ok]
    exact .inl (by constructor <;> trivial)
  | Properties =>
    simp only [next, Std.bind_ok, ↓reduceIte, Owner.read, Full.propertyRead]
    apply WP.spec_bind (reader.scan_doc_spec src head.items.span.stop .Normal mode)
    intro item hi
    simp only [specGoal, ← hm] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [failed, WP.spec_ok]
      exact .inr (.inl ⟨e, rfl, rfl⟩)
    | Ok t =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show (specToken t).kind = specTokenKind t.kind by rfl,
        show specTokenKind .At = .at by rfl]
      by_cases ha : specTokenKind t.kind = .at
      · simp only [ite_eq_left ha, failed, WP.spec_ok]
        exact .inr (.inr ⟨t.span.start, rfl, rfl⟩)
      · simp only [ite_eq_right ha, request_eq, WP.spec_ok]
        exact .inl (by constructor <;> trivial)

end seedbed_typescript.parser.driver.comma
