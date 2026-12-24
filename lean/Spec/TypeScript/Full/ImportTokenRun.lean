import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.TypeCloseRun
import Spec.TypeScript.Full.InitializerRun
import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

def importWord (src : Read.Input) (ctx : Context) (pos : Nat) (k : TokenKind) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = k then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else .hit t t.span.stop {tokens := [t]}
    else .fail .miss

def importToken (src : Read.Input) (ctx : Context) (pos : Nat) (k : TokenKind) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = k then .hit t t.span.stop {tokens := [t]} else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {r : Rule} {k : TokenKind} {α β : Type}

theorem eval_importWord {src : Read.Input} (ne : k ≠ .eof) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (typeKeyword k) = importWord src ctx pos k :=
  Read.eval_typeKeyword (src := src) _ ne

theorem eval_importToken {src : Read.Input} (ne : k ≠ .eof) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (tok k) = importToken src ctx pos k := by
  rw [tok, Doc.eval, importToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = k
    · simp [h, ne]
    · simp [h]

theorem eval_importRequired {src : Read.Input} (ne : k ≠ .eof) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (requiredRight k) = typeCloseRequired src ctx pos k :=
  eval_requiredRight (src := src) ne

theorem eval_importMap (f : Context → α → β) (body : Body r α) :
    eval src call ctx pos (.mapWithContext f body) =
      bindReply (eval src call ctx pos body) (fun v q => .hit (f ctx v) q {}) := by
  rw [eval_mapWithContext]
  cases eval src call ctx pos body <;> simp [bindReply, Derivation.append]

theorem import_bind_hit (v : α) (q : Nat) (tr : Derivation) (k : α → Nat → Reply β) :
    bindReply (.hit v q tr) k = prependReply tr (k v q) := by
  cases h : k v q <;> simp only [bindReply, h, prependReply]

theorem import_cut_bind (p : Nat) (a : Reply α) (f : α → Nat → Reply β) :
    cutReply p (bindReply a f) = bindReply (cutReply p a) (fun v q => cutReply p (f v q)) := by
  cases a with
  | fail why => cases why <;> rfl
  | hit v q tr =>
    simp only [cutReply, import_bind_hit]
    cases f v q with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem import_cut_stable (a : Reply α) (p : Nat) (no : a ≠ .fail .miss) : cutReply p a = a := by
  cases a with
  | fail why => cases why <;> first | rfl | exact False.elim (no rfl)
  | hit => rfl

theorem import_required_noMiss {src : Read.Input} : typeCloseRequired src ctx pos k ≠ .fail .miss := by
  unfold typeCloseRequired
  split
  · simp
  split <;> simp

theorem import_cut_required {src : Read.Input} :
    cutReply start (typeCloseRequired src ctx pos k) = typeCloseRequired src ctx pos k :=
  import_cut_stable _ _ import_required_noMiss

theorem import_cut_close {src : Read.Input} : cutReply start (typeCloseReply src ctx pos k) = typeCloseReply src ctx pos k :=
  import_cut_stable _ _ typeCloseReply_committed

theorem import_cut_opt (a : Reply α) :
    cutReply start (optReply pos a) = optReply pos a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem import_cut_hit (v : α) (q : Nat) (tr : Derivation) : cutReply start (.hit v q tr) = .hit v q tr :=
  rfl

theorem import_cut_twice (a : Reply α) (p q : Nat) : cutReply p (cutReply q a) = cutReply q a := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => rfl

end Spec.TypeScript.Full
