import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.NamedEntryRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos stop q fuel : Nat} {first tr : Derivation}
  {element : Nat → Reply Node} {items done : Items Node} {value : Node}

def commaAfterReply (src : Source) (ctx : Context) (items : Items Node) (value : Node)
    (pos : Nat) : Reply (Items Node) :=
  match namedCommaReply src ctx pos with
  | .fail .miss => .hit (pushArray items value pos false) pos {}
  | .fail why => .fail why
  | .hit _ next first => .hit (pushArray items value next true) next first

theorem commaAfterReply_committed :
    commaAfterReply src ctx items value pos ≠ .fail .miss := by
  unfold commaAfterReply
  cases namedCommaReply src ctx pos with
  | fail why => cases why <;> simp
  | hit => simp

theorem commaAfterReply_bounds (valid : pos ≤ src.length)
    (hit : commaAfterReply src ctx items value pos = .hit done stop tr) :
    done.span = ⟨items.span.start, stop⟩ ∧ pos ≤ stop ∧ stop ≤ src.length := by
  unfold commaAfterReply at hit
  split at hit
  · cases hit
    exact ⟨rfl, Nat.le_refl _, valid⟩
  · contradiction
  next cursor q first hc =>
    cases hit
    have step := (namedCommaReply_progress hc).2
    exact ⟨rfl, Nat.le_of_lt step.1, step.2⟩

theorem commaEntry_remaining (progress : ArrayProgress src element) (valid : pos ≤ src.length)
    (bound : src.length - pos < fuel + 1) (child : element pos = .hit value q first)
    (hit : commaAfterReply src ctx items value q = .hit done stop tr) :
    src.length - stop < fuel := by
  have item := progress valid child
  have after := (commaAfterReply_bounds item.2 hit).2
  have step := Nat.lt_of_lt_of_le item.1 after.1
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step after.2) step)
    (Nat.le_of_lt_succ bound)

def commaPair (src : Source) (ctx : Context) (element : Nat → Reply Node) (pos : Nat) :
    Reply (Token × Node) :=
  match namedCommaToken src ctx pos with
  | .fail why => .fail why
  | .hit token q first =>
    match element q with
    | .fail why => .fail why
    | .hit v next rest => .hit (token, v) next (first.append rest)

def CommaProgress (src : Source) (element : Nat → Reply Node) : Prop :=
  ∀ {p value q first}, p ≤ src.length → element p = .hit value q first →
    p ≤ q ∧ q ≤ src.length

theorem ArrayProgress.comma (h : ArrayProgress src element) : CommaProgress src element := by
  intro p v q tr valid hit
  have step := h valid hit
  exact ⟨Nat.le_of_lt step.1, step.2⟩

private theorem commaPair_progress {pair : Token × Node} (progress : CommaProgress src element)
    (hit : commaPair src ctx element pos = .hit pair stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold commaPair at hit
  split at hit
  · contradiction
  next t q first hc =>
    have step := namedCommaToken_progress hc
    split at hit
    · contradiction
    next v last rest he =>
      cases hit
      have child := progress step.2 he
      exact ⟨Nat.lt_of_lt_of_le step.1 child.1, child.2⟩

theorem commaGather_rebase (progress : CommaProgress src element)
    (enough : src.length - pos < fuel) :
    gather (commaPair src ctx element) pos fuel =
      gather (commaPair src ctx element) pos (src.length - pos + 1) := by
  suffices ∀ more, src.length - pos < more →
      gather (commaPair src ctx element) pos fuel = gather (commaPair src ctx element) pos more from
    this _ (Nat.lt_succ_self _)
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    intro more large
    cases more with
    | zero => exact False.elim (Nat.not_lt_zero _ large)
    | succ more =>
      rw [gather, gather]
      cases h : commaPair src ctx element pos with
      | fail why => cases why <;> rfl
      | hit pair next rest =>
        have step := commaPair_progress progress h
        have lt := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1
        dsimp only
        rw [ih (pos := next) (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))
          more (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ large))]

end Spec.TypeScript.Full
