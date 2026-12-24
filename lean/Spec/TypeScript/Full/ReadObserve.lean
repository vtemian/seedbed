import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {owner : Rule} {α : Type} {entry : Option Nat} {src : Source} {call : Call Out}
  {ctx : Context} {pos stop : Nat} {goal : Goal} {token : Token} {trace : Derivation}

theorem observe_hit_iff {a : Form Out owner α} {x : α} :
    eval entry src call ctx pos (.observe a) = .hit x stop trace ↔
      (∃ q tr, eval entry src call ctx pos a = .hit x q tr) ∧ stop = pos ∧ trace = {} := by
  rw [eval]
  cases eval entry src call ctx pos a <;> simp [eq_comm]

theorem observe_fail_iff {a : Form Out owner α} {reason : Failure} :
    eval entry src call ctx pos (.observe a) = .fail reason ↔
      eval entry src call ctx pos a = .fail reason := by
  rw [eval]
  cases eval entry src call ctx pos a <;> simp

theorem peek_hit_iff :
    eval (owner := owner) entry src call ctx pos (.peek goal) = .hit token stop trace ↔
      Reader.scan ⟨ctx.mode, entry⟩ src pos goal = .ok token ∧ stop = pos ∧ trace = {} := by
  rw [eval]
  cases Reader.scan ⟨ctx.mode, entry⟩ src pos goal <;> simp [eq_comm]

theorem peek_fail_iff {reason : Failure} :
    eval (owner := owner) entry src call ctx pos (.peek goal) = .fail reason ↔
      ∃ d, Reader.scan ⟨ctx.mode, entry⟩ src pos goal = .error d ∧ reason = .lexical d := by
  rw [eval]
  cases Reader.scan ⟨ctx.mode, entry⟩ src pos goal <;> simp [eq_comm]

theorem peek_guard (p : Context → Token → Bool) (h : Reader.scan ⟨ctx.mode, entry⟩ src pos goal = .ok token) :
    eval (owner := owner) entry src call ctx pos (.guard p (.peek goal)) =
      if p ctx token then .hit token pos {} else .fail .miss := by
  rw [eval, eval, h]

variable {β : Type} {r : Rule}

theorem negative_iff (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (a : Form Out r α) :
    eval entry src call ctx pos (.negative a) = .hit () pos {} ↔
      eval entry src call ctx pos (.look a) = .fail .miss := by
  rw [eval_negative, eval_look]
  cases eval entry src call ctx pos a with
  | hit => simp [negativeReply, lookReply]
  | fail reason => cases reason <;> simp [negativeReply, lookReply, Failure.speculate]

theorem look_iff (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (a : Form Out r α) :
    eval entry src call ctx pos (.look a) = .hit () pos {} ↔
      ∃ value next trace, eval entry src call ctx pos a = .hit value next trace := by
  rw [eval_look]
  cases eval entry src call ctx pos a <;> simp [lookReply]

theorem eval_double_negative (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (a : Form Out r α) :
    eval entry src call ctx pos (.negative (.negative a)) = eval entry src call ctx pos (.look a) := by
  rw [eval_negative, eval_negative, eval_look]
  cases eval entry src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem negative_continue (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (a : Form Out r α) (b : Form Out r β)
    (miss : eval entry src call ctx pos (.look a) = .fail .miss) :
    eval entry src call ctx pos (.map Prod.snd (.seq (.negative a) b)) = eval entry src call ctx pos b := by
  rw [eval, eval, (negative_iff src call ctx pos a).mpr miss]
  dsimp only
  cases eval entry src call ctx pos b <;> rfl

end Spec.TypeScript.Initial.Doc
