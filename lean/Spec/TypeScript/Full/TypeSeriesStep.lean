import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ConstituentRun

namespace Spec.TypeScript.Full.TypeSeries

open Initial

def owner : TypeSeries → Rule
  | .union => .union_type
  | .intersection => .intersection_type

def read (s : TypeSeries) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match s with
  | .union => call .intersection_type ctx pos
  | .intersection => call .type_operator ctx pos

def checked (ctx : Context) (pos : Nat) (candidate : Reply Node) : Reply Node :=
  match candidate with
  | .fail why => .fail why
  | .hit n stop tr => if ctx.flags.typeProbe then .hit n stop tr else .fail (.syntaxError pos)

def operand (s : TypeSeries) (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply Node :=
  cutReply pos (choiceReply
    (checked ctx pos (choiceReply (call .function_type ctx pos) (call .constructor_type ctx pos)))
    (constituentReply src ctx pos s (s.read call ctx pos)))

def marked (s : TypeSeries) (label : String) (pos stop : Nat) (lead : Option Token)
    (tr : Derivation) : Derivation :=
  ⟨lead.toList ++ tr.tokens, ⟨s.owner, label, pos, stop⟩ :: tr.marks⟩

def step (s : TypeSeries) (src : Read.Input) (ctx : Context) (call : Call Value)
    (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = s.token then
      match s.operand src ctx call t.span.stop with
      | .fail why => .fail why
      | .hit n stop tr => .hit n stop (s.marked "more" pos stop (some t) tr)
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {s : TypeSeries}
  {member : Body s.owner Node} {t : Token}

theorem operand_committed : s.operand src ctx call pos ≠ .fail .miss := by
  have h : ∀ a : Reply Node, cutReply pos a ≠ .fail .miss := by
    intro a
    cases a with
    | fail why => cases why <;> simp [cutReply]
    | hit => simp [cutReply]
  exact h _

theorem eval_next {src : Read.Input} (h : ∀ p, Doc.eval src.entry src.bytes call ctx p member = s.read call ctx p)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = s.token) :
    Doc.eval src.entry src.bytes call ctx pos (s.next member) =
      match s.operand src ctx call t.span.stop with
      | .fail why => .fail why
      | .hit n stop tr => .hit (t, n) stop { tr with tokens := t :: tr.tokens } := by
  have ht : t.kind = s.token ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; cases s <;> decide⟩
  rw [TypeSeries.next, Doc.eval, tok, Doc.eval, hs]
  simp only [ite_eq_left ht, Doc.eval_cut, Doc.eval_choice, ungroupedCallable_result]
  have gap := eval_constituentReply (src := src) (call := call) (ctx := ctx)
    (pos := t.span.stop) s member
  rw [Doc.eval_choice, h] at gap
  rw [h, gap]
  unfold operand checked
  cases cutReply t.span.stop (choiceReply
    (match choiceReply (call .function_type ctx t.span.stop) (call .constructor_type ctx t.span.stop) with
    | .fail why => Reply.fail why
    | .hit n q tr => if ctx.flags.typeProbe then Reply.hit n q tr else Reply.fail (.syntaxError t.span.stop))
    (constituentReply src ctx t.span.stop s (s.read call ctx t.span.stop))) <;> rfl

theorem eval_next_miss {src : Read.Input} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind ≠ s.token) :
    Doc.eval src.entry src.bytes call ctx pos (s.next member) = .fail .miss := by
  simp [TypeSeries.next, Doc.eval, tok, hs, hk]

theorem eval_tail {src : Read.Input} (more : Alternative s.owner) (enabledMore : enabled _ more ctx = true)
    (label : more.val = "more") (h : ∀ p, Doc.eval src.entry src.bytes call ctx p member = s.read call ctx p) :
    Doc.eval src.entry src.bytes call ctx pos (s.tail more member) = s.step src ctx call pos := by
  rw [TypeSeries.tail, Doc.eval_tag, ite_eq_left enabledMore, label, Doc.eval, step]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [TypeSeries.next, Doc.eval, tok, hs, markReply]
  | ok x =>
    by_cases hk : x.kind = s.token
    · simp only [eval_next h hs hk, ite_eq_left hk]
      cases s.operand src ctx call x.span.stop <;> rfl
    · simp only [eval_next_miss hs hk, ite_eq_right hk]
      rfl

end Spec.TypeScript.Full.TypeSeries
