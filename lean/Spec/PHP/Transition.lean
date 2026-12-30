import Spec.PHP.Postorder

namespace Spec.PHP.Initial

inductive Mode where
  | top
  | operand (plus star : Option Nat)
  | value (plus : Option Nat)
  deriving DecidableEq, Repr

def Phase.mode : Phase → Mode
  | .top => .top
  | .operand _ _ l p => .operand (l.map Prod.snd) (p.map Prod.snd)
  | .value _ _ l _ => .value (l.map Prod.snd)

def Mode.credit : Mode → Nat
  | .top => 0
  | .operand plus _ | .value plus => plus.isSome.toNat

def Mode.expected : Mode → Expected
  | .top => .statement
  | .operand .. => .integer
  | .value .. => .operatorOrEnd

private def sumRows : SumLeft → List Row
  | none => []
  | some (e, _) => e.post

private def productRows : ProductLeft → List Row
  | none => []
  | some (p, _) => p.post

def Phase.rows : Phase → List Row
  | .top => []
  | .operand i j l p => .header i j :: (sumRows l ++ productRows p)
  | .value i j l p => .header i j :: (sumRows l ++ p.post)

def State.rows (s : State) : List Row := encode s.done ++ s.phase.rows

def numberRow (star : Option Nat) (i : Nat) : Row :=
  match star with
  | none => .number i
  | some op => .times op i

def addition : Option Nat → List Row
  | none => []
  | some op => [.add op]

def transition (m : Mode) (t : Token) : Except Expected (Mode × List Row) :=
  match m with
  | .top =>
    match t.kind with
    | .html => .ok (.top, [.html t.start t.stop])
    | .semicolon => .ok (.top, [.empty t.start t.stop])
    | .echo => .ok (.operand none none, [.header t.start t.stop])
    | _ => .error .statement
  | .operand plus star =>
    if t.kind = .integer ∧ t.stop = t.start + 1 then
      .ok (.value plus, [numberRow star t.start])
    else .error .integer
  | .value plus =>
    match t.kind with
    | .semicolon => .ok (.top, addition plus ++ [.echo t.start t.stop])
    | .plus =>
      if t.stop = t.start + 1 then .ok (.operand (some t.start) none, addition plus)
      else .error .operatorOrEnd
    | .star =>
      if t.stop = t.start + 1 then .ok (.operand plus (some t.start), [])
      else .error .operatorOrEnd
    | _ => .error .operatorOrEnd

theorem transition_bound {m m' : Mode} {t : Token} {rows : List Row}
    (h : transition m t = .ok (m', rows)) :
    rows.length + m'.credit ≤ m.credit + 1 := by
  cases m with
  | top =>
    cases ht : t.kind <;> simp [transition, ht] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      exact Nat.le_refl _
  | operand plus star =>
    rw [transition] at h
    split at h
    · cases h
      exact Nat.le_of_eq (Nat.add_comm 1 _)
    · contradiction
  | value plus =>
    cases ht : t.kind <;> by_cases hw : t.stop = t.start + 1 <;> simp [transition, ht, hw] at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      cases plus <;> simp [Mode.credit, addition]

private theorem product_rows (p : ProductLeft) (i : Nat) :
    (productOf p i).post = productRows p ++ [numberRow (p.map Prod.snd) i] := by
  cases p <;> simp [productOf, Product.post, productRows, numberRow]

private theorem sum_rows (l : SumLeft) (p : Product) :
    (expressionOf l p).post = sumRows l ++ p.post ++ addition (l.map Prod.snd) := by
  cases l <;> simp [expressionOf, Expression.post, sumRows, addition]

def applyRows (s : State) (t : Token) : Except Error (Mode × List Row) :=
  match transition s.phase.mode t with
  | .ok (m, rows) => .ok (m, s.rows ++ rows)
  | .error want => .error (.unexpected want t)

theorem transition_eq (s : State) (t : Token) :
    applyRows s t = (advance s t).map fun next => (next.phase.mode, next.rows) := by
  obtain ⟨done, q⟩ := s
  cases q with
  | top =>
    cases h : t.kind <;>
      simp [applyRows, transition, advance, h, Except.map, Phase.mode, Phase.expected, State.rows,
        Phase.rows, encode, Statement.post, sumRows, productRows]
  | operand i j l p =>
    by_cases h : t.kind = .integer ∧ t.stop = t.start + 1 <;>
      simp [applyRows, transition, advance, h, Except.map, Phase.mode, Phase.expected, State.rows,
        Phase.rows, product_rows]
  | value i j l p =>
    cases h : t.kind <;> by_cases hw : t.stop = t.start + 1 <;>
      simp [applyRows, transition, advance, h, hw, Except.map, Phase.mode, Phase.expected, State.rows,
        Phase.rows, encode, Statement.post, sumRows, productRows, sum_rows]

theorem transition_hit {s : State} {t : Token} {m : Mode} {rows : List Row}
    (h : transition s.phase.mode t = .ok (m, rows)) :
    ∃ next, advance s t = .ok next ∧ next.phase.mode = m ∧ next.rows = s.rows ++ rows := by
  have eq := transition_eq s t
  rw [applyRows, h] at eq
  cases ha : advance s t with
  | error => simp [ha, Except.map] at eq
  | ok next =>
    refine ⟨next, rfl, ?_⟩
    simpa [ha, Except.map] using eq.symm

theorem transition_miss {s : State} {t : Token} {want : Expected}
    (h : transition s.phase.mode t = .error want) :
    advance s t = .error (.unexpected want t) := by
  have eq := transition_eq s t
  rw [applyRows, h] at eq
  cases ha : advance s t <;> simp [ha, Except.map] at eq ⊢
  exact eq.symm

theorem finish_mode (s : State) (endPos : Nat) :
    (finish s endPos).map encode =
      if s.phase.mode = .top then .ok s.rows
      else .error (.unexpected s.phase.mode.expected (eof endPos)) := by
  obtain ⟨done, q⟩ := s
  cases q <;> simp [finish, Phase.mode, Phase.expected, Mode.expected, State.rows, Phase.rows, Except.map]

example : transition (.value (some 14)) ⟨.star, 18, 19⟩ =
    .ok (.operand (some 14) (some 18), []) := rfl

example : transition (.operand (some 14) (some 18)) ⟨.integer, 20, 21⟩ =
    .ok (.value (some 14), [.times 18 20]) := rfl

example : transition (.value (some 14)) ⟨.semicolon, 21, 22⟩ =
    .ok (.top, [.add 14, .echo 21 22]) := rfl

example : transition (.value (some 14)) ⟨.plus, 21, 22⟩ =
    .ok (.operand (some 21) none, [.add 14]) := rfl

example : transition (.operand none none) ⟨.integer, 12, 14⟩ = .error .integer := rfl

end Spec.PHP.Initial
