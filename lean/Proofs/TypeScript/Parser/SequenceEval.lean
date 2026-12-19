import Spec.TypeScript.Grammar

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def bindReply {α β : Type} (arg : Reply α) (next : α → Nat → Reply β) : Reply β :=
  match arg with
  | .fail reason => .fail reason
  | .hit x q first =>
    match next x q with
    | .fail reason => .fail reason
    | .hit y last rest => .hit y last (first.append rest)

def markReply {α : Type} (r : Rule) (label : String) (pos : Nat) (ans : Reply α) : Reply α :=
  match ans with
  | .fail reason => .fail reason
  | .hit x q trace => .hit x q { trace with marks := ⟨r, label, pos, q⟩ :: trace.marks }

def optReply {α : Type} (pos : Nat) (ans : Reply α) : Reply (Option α) :=
  match ans with
  | .fail .miss => .hit none pos {}
  | .fail reason => .fail reason
  | .hit x q trace => .hit (some x) q trace

variable {α β γ : Type} {Out : Rule → Type} {r : Rule}

theorem bindReply_assoc (arg : Reply α) (next : α → Nat → Reply β) (last : β → Nat → Reply γ) :
    bindReply (bindReply arg next) last = bindReply arg (fun x q => bindReply (next x q) last) := by
  cases arg with
  | fail => rfl
  | hit x p first =>
    cases h : next x p with
    | fail => simp [bindReply, h]
    | hit y q rest =>
      cases h' : last y q <;> simp [bindReply, h, h', Derivation.append]

theorem bindReply_pure (x : α) (p : Nat) (next : α → Nat → Reply β) :
    bindReply (.hit x p {}) next = next x p := by
  cases h : next x p <;> simp [bindReply, h, Derivation.append]

variable (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)

theorem eval_seq (a : Form Out r α) (b : Form Out r β) :
    eval src call ctx pos (.seq a b) =
      bindReply (eval src call ctx pos a) (fun x q =>
        bindReply (eval src call ctx q b) (fun y last => .hit (x, y) last {})) := by
  rw [eval]
  cases eval src call ctx pos a with
  | fail => rfl
  | hit x q first =>
    cases h : eval src call ctx q b <;> simp [bindReply, h, Derivation.append]

theorem eval_map (f : α → β) (a : Form Out r α) :
    eval src call ctx pos (.map f a) =
      bindReply (eval src call ctx pos a) (fun x q => .hit (f x) q {}) := by
  rw [eval]
  cases eval src call ctx pos a <;> simp [bindReply, Derivation.append]

theorem eval_opt (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) (a : Body r α) :
    eval src call ctx pos (opt a) = optReply pos (eval src call ctx pos a) := by
  unfold opt
  rw [eval, eval]
  cases eval src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem eval_tag (label : Spec.TypeScript.Alternative r) (a : Form Out r α) :
    eval src call ctx pos (.tag label a) =
      if enabled r label ctx then markReply r label.val pos (eval src call ctx pos a)
      else .fail .miss := by
  rw [eval]
  split <;> rfl

theorem eval_here : eval (owner := r) src call ctx pos .here = .hit pos pos {} := by rw [eval]

theorem eval_ref (s : Rule) :
    eval (owner := r) src call ctx pos (.ref s) = call s ctx pos := by rw [eval]

end seedbed_typescript.parser
