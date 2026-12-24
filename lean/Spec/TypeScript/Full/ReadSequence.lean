import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α β : Type} {entry : Option Nat}
  {src : Source} {call : Call Out} {ctx : Context} {pos : Nat}

theorem eval_seq (a : Form Out r α) (b : Form Out r β) :
    eval entry src call ctx pos (.seq a b) =
      bindReply (eval entry src call ctx pos a) (fun x q =>
        bindReply (eval entry src call ctx q b) (fun y last => .hit (x, y) last {})) := by
  rw [eval]
  cases eval entry src call ctx pos a with
  | fail => rfl
  | hit x q first =>
    cases h : eval entry src call ctx q b <;> simp [bindReply, h, Derivation.append]

theorem eval_map (f : α → β) (a : Form Out r α) :
    eval entry src call ctx pos (.map f a) =
      bindReply (eval entry src call ctx pos a) (fun x q => .hit (f x) q {}) := by
  rw [eval]
  cases eval entry src call ctx pos a <;> simp [bindReply, Derivation.append]

theorem eval_importMap (f : Context → α → β) (body : Form Out r α) :
    eval entry src call ctx pos (.mapWithContext f body) =
      bindReply (eval entry src call ctx pos body) (fun v q => .hit (f ctx v) q {}) := by
  rw [eval_mapWithContext]
  cases eval entry src call ctx pos body <;> simp [bindReply, Derivation.append]

theorem eval_attempt (a : Form Out r α) :
    eval entry src call ctx pos (.attempt a) = attemptReply (eval entry src call ctx pos a) := by
  rw [eval]
  rfl

theorem eval_within {scope : Scope} (a : Form Out r α) :
    eval entry src call ctx pos (.within scope a) = eval entry src call (ctx.enter scope) pos a := by
  rw [eval]

theorem eval_source : eval (owner := r) entry src call ctx pos .source = .hit src pos {} := by rw [eval]

end Spec.TypeScript.Initial.Doc
