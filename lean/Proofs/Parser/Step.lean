import Proofs.Parser.Pass
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def Shaped : Spec.Res Spec.Value → Prop
  | .ok (.val _) _ => True
  | .fail => True
  | .error => True
  | _ => False

def resOf : Spec.Outcome Spec.Value → Spec.Res Spec.Value
  | .matched v q => .ok (.val v) q
  | .noMatch => .fail
  | .error => .error

theorem growLoop_shaped {round : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)}
    (hr : ∀ b r, round b = some r → Shaped r) :
    ∀ k best e res, Spec.growLoop round k best e = some res → Shaped best → Shaped res
  | 0, _, _, _, h, _ => by simp [Spec.growLoop] at h
  | k + 1, best, e, res, h, hb => by
    simp only [Spec.growLoop] at h
    cases hround : round best with
    | none => simp [hround] at h
    | some r =>
      have hs := hr best r hround
      simp only [hround, Option.bind_some] at h
      match r, hs with
      | .ok t q, hs =>
        simp only [] at h
        split at h
        · exact growLoop_shaped hr k _ _ _ h hs
        · cases h; exact hb
      | .fail, _ => cases h; exact hb
      | .error, _ => cases h; trivial

theorem ruleRes_shaped {X : Type} (g : Spec.Grammar (Spec.Rule X) Spec.Value) (toks : List Spec.Tok)
    (r : Spec.Rule X) (p : Nat) (x : Spec.Res Spec.Value) : Shaped (Spec.ruleRes g toks r p x) := by
  cases x <;> trivial

theorem run_shaped {X : Type} [DecidableEq X] (g : Spec.Grammar (Spec.Rule X) Spec.Value)
    (src : List Nat) (toks : List Spec.Tok) :
    ∀ n p r res, Spec.run g src toks n p r = some res → Shaped res
  | 0, _, _, _, h => by simp [Spec.run] at h
  | n + 1, p, r, res, h => by
    simp only [Spec.run] at h
    split at h
    · refine growLoop_shaped (fun b x hx => ?_) _ _ _ _ h trivial
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ruleRes_shaped _ _ _ _ _
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ruleRes_shaped _ _ _ _ _

theorem run_of_parseRule {X : Type} [DecidableEq X] {g : Spec.Grammar (Spec.Rule X) Spec.Value}
    {src : List Nat} {toks : List Spec.Tok} {n p : Nat} {r : Spec.Rule X}
    {o : Spec.Outcome Spec.Value} (h : Spec.parseRule g src toks n r p = some o) :
    Spec.run g src toks n p r = some (resOf o) := by
  obtain ⟨res, hres, ho⟩ := Option.map_eq_some_iff.mp h
  rw [hres]
  have hs := run_shaped g src toks n p r res hres
  subst ho
  match res, hs with
  | .ok (.val v) q, _ => rfl
  | .fail, _ => rfl
  | .error, _ => rfl

theorem parseRule_of_run {X : Type} [DecidableEq X] {g : Spec.Grammar (Spec.Rule X) Spec.Value}
    {src : List Nat} {toks : List Spec.Tok} {n p : Nat} {r : Spec.Rule X}
    (h : Spec.run g src toks n p r = none) : Spec.parseRule g src toks n r p = none := by
  simp [Spec.parseRule, h]

theorem run_none_of_parseRule {X : Type} [DecidableEq X] {g : Spec.Grammar (Spec.Rule X) Spec.Value}
    {src : List Nat} {toks : List Spec.Tok} {n p : Nat} {r : Spec.Rule X}
    (h : Spec.parseRule g src toks n r p = none) : Spec.run g src toks n p r = none := by
  simpa [Spec.parseRule] using h

def Solid (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    Spec.isLayoutKind (toks.val[hit.«end».val - 1]).kind = false
  | .Ok none => True
  | .Err _ => True

def MemoSolid (toks : alloc.vec.Vec token.Token) (memo : List MemoRow) : Prop :=
  ∀ i (h : i < memo.length) rule node e, memoAt memo[i] rule = .Matched node e →
    Solid toks (.Ok (some ⟨node, e⟩))

abbrev RuleFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser)

abbrev IfOk {T E : Type} (r : core.result.Result T E) (P : Prop) : Prop :=
  match r with
  | .Ok _ => P
  | .Err _ => True

def rank {X : Type} : Spec.Rule X → Nat
  | .file => 50
  | .statements => 49
  | .statement => 48
  | .compound_stmt => 47
  | .simple_stmts => 47
  | .simple_stmt => 46
  | .pass_stmt => 45
  | .raise_stmt => 45
  | .assignment => 45
  | .type_alias => 45
  | .return_stmt => 45
  | .import_stmt => 45
  | .del_stmt => 45
  | .yield_stmt => 45
  | .assert_stmt => 45
  | .break_stmt => 45
  | .continue_stmt => 45
  | .global_stmt => 45
  | .nonlocal_stmt => 45
  | .star_expressions => 44
  | .yield_expr => 44
  | .star_expression => 43
  | .named_expression => 42
  | .assignment_expression => 41
  | .expression => 40
  | .lambdef => 39
  | .disjunction => 38
  | .conjunction => 37
  | .inversion => 36
  | .comparison => 35
  | .bitwise_or => 34
  | .compare_op_bitwise_or_pair => 34
  | .bitwise_xor => 33
  | .bitwise_and => 32
  | .shift_expr => 31
  | .sum => 30
  | .term => 29
  | .factor => 28
  | .power => 27
  | .await_primary => 26
  | .primary => 25
  | .atom => 24
  | .group => 23
  | .strings => 23
  | .tuple => 23
  | .genexp => 23
  | .list => 23
  | .listcomp => 23
  | .dict => 23
  | .set => 23
  | .dictcomp => 23
  | .setcomp => 23
  | .arguments => 44
  | .slices => 44
  | .ext _ => 100

def SeedsFit {X : Type} (rule : Spec.Rule X) (seeds : Seeds) (pos : Nat) : Prop :=
  ∀ m i best, seeds m i = some best →
    i < pos ∨ (i = pos ∧ rank rule < rank (specRule (X := X) m))

deriving instance DecidableEq for Memoized

def addSeed (seeds : Seeds) (m : Memoized) (pos : Nat) (best : Spec.Res Spec.Value) : Seeds :=
  fun m' i => if m' = m ∧ i = pos then some best else seeds m' i

theorem SeedsFit.empty {X : Type} (rule : Spec.Rule X) (pos : Nat) : SeedsFit rule noSeeds pos :=
  fun _ _ _ h => nomatch h

theorem SeedsFit.later {X : Type} {rule rule' : Spec.Rule X} {seeds : Seeds} {pos q : Nat}
    (h : SeedsFit rule seeds pos) (hq : pos < q) : SeedsFit rule' seeds q := by
  intro m i best hs
  rcases h m i best hs with hi | ⟨hi, -⟩
  · exact Or.inl (Nat.lt_trans hi hq)
  · exact Or.inl (hi ▸ hq)

theorem SeedsFit.lower {X : Type} {rule rule' : Spec.Rule X} {seeds : Seeds} {pos : Nat}
    (h : SeedsFit rule seeds pos) (hr : rank rule' < rank rule) : SeedsFit rule' seeds pos := by
  intro m i best hs
  rcases h m i best hs with hi | ⟨hi, hk⟩
  · exact Or.inl hi
  · exact Or.inr ⟨hi, Nat.lt_trans hr hk⟩

theorem SeedsFit.none_at {X : Type} {rule : Spec.Rule X} {seeds : Seeds} {pos : Nat} {m : Memoized}
    (h : SeedsFit rule seeds pos) (hr : ¬ rank rule < rank (specRule (X := X) m)) :
    seeds m pos = none := by
  cases hs : seeds m pos with
  | none => rfl
  | some best =>
    rcases h m pos best hs with hi | ⟨-, hk⟩
    · exact absurd hi (Nat.lt_irrefl _)
    · exact absurd hk hr

theorem SeedsFit.add {X : Type} {rule : Spec.Rule X} {seeds : Seeds} {pos : Nat} {m : Memoized}
    (best : Spec.Res Spec.Value) (h : SeedsFit (specRule (X := X) m) seeds pos)
    (hr : rank rule < rank (specRule (X := X) m)) : SeedsFit rule (addSeed seeds m pos best) pos := by
  intro m' i b hs
  simp only [addSeed] at hs
  split at hs
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Or.inr ⟨rfl, hr⟩
  · rcases h m' i b hs with hi | ⟨hi, hk⟩
    · exact Or.inl hi
    · exact Or.inr ⟨hi, Nat.lt_trans hr hk⟩

def RulePost {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (rule : Spec.Rule X) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds s'.nodes.val s'.memo.val) ∧
    Agrees st (specSrc src) (specToks toks) rule pos.val fuel s'.nodes.val r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def EndsEof (toks : alloc.vec.Vec token.Token) : Prop :=
  ∃ h : 0 < toks.val.length, (toks.val[toks.val.length - 1]).kind = .EndOfFile

theorem next_lt_at {toks : alloc.vec.Vec token.Token} {s : Parser} (he : EndsEof toks)
    (ht : s.tokens = toks) {p : Nat} (hlt : p < s.tokens.val.length) {k : token.TokenKind}
    (hk : (s.tokens.val[p]).kind = k) (hne : k ≠ .EndOfFile) : p + 1 < toks.val.length := by
  subst ht
  obtain ⟨h0, hl⟩ := he
  by_contra hc
  have hp : p = s.tokens.val.length - 1 := by scalar_tac
  subst hp
  exact hne (hk ▸ hl)

def RuleSpec {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (rule : Spec.Rule X) (f : RuleFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length → MemoCorrect st (specSrc src) (specToks toks) seeds s.nodes.val s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => RulePost st toks src seeds rule pos (b.val / 2) s r s' ⦄

end seedbed_python.parser
