import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

def prependReply {α : Type} (first : Derivation) : Reply α → Reply α
  | .fail reason => .fail reason
  | .hit value stop rest => .hit value stop (first.append rest)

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

theorem eval_opt (a : Form Out r α) :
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

def choiceReply {α : Type} (first second : Reply α) : Reply α :=
  match first with
  | .fail .miss => second
  | other => other

theorem eval_choice (a b : Form Out r α) :
    eval src call ctx pos (.choice a b) =
      choiceReply (eval src call ctx pos a) (eval src call ctx pos b) := by
  rw [eval]
  rfl

def cutReply {α : Type} (pos : Nat) (ans : Reply α) : Reply α :=
  match ans with
  | .fail .miss => .fail (.syntaxError pos)
  | other => other

theorem eval_cut (a : Form Out r α) :
    eval src call ctx pos (.cut a) = cutReply pos (eval src call ctx pos a) := by
  rw [eval]
  rfl

def attemptReply {α : Type} (ans : Reply α) : Reply α :=
  match ans with
  | .fail reason => .fail reason.speculate
  | other => other

theorem eval_attempt (a : Form Out r α) :
    eval src call ctx pos (.attempt a) = attemptReply (eval src call ctx pos a) := by
  rw [eval]
  rfl

theorem eval_many (a : Form Out r α) :
    eval src call ctx pos (.many a) =
      gather (fun q => eval src call ctx q a) pos (src.length - pos + 1) := by rw [eval]

namespace CombinatorExamples

private abbrev Probe := Form (fun _ => Token) .expression

private def probe (a : Probe α) (input : Source := []) (depth : Nat := 1) : Reply α :=
  eval input (run (fun _ => none) input depth) (.root .ts) 0 a

example : probe (opt (tok .comma)) = .hit none 0 {} := by decide +kernel
example : probe (opt (.cut (tok .comma))) = .fail (.syntaxError 0) := by decide +kernel
example : probe (opt (.attempt (.cut (tok .comma)))) = .hit none 0 {} := by decide +kernel
example : probe (opt (tok .comma)) [0] = .fail (.lexical ⟨.unexpectedByte, 0⟩) := by decide +kernel
example : probe (.many (opt (tok .comma))) = .fail .noProgress := by decide +kernel
example : probe (opt (.ref .type)) = .fail (.pending .type) := by decide +kernel
example : probe (opt (.ref .type)) [] 0 = .fail .exhausted := by decide +kernel

end CombinatorExamples

end Spec.TypeScript.Initial
