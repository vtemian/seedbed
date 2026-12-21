import Spec.TypeScript.EvalSettled
import Spec.TypeScript.Grammar
import Spec.TypeScript.Weight

namespace Spec.TypeScript.Initial

def checked (r : Rule) : Bool :=
  match grammar r with
  | none => true
  | some body => guarded grammar false body && (!strict r || advances body)

theorem grammar_checked (r : Rule) : checked r = true := by
  cases r <;> decide +kernel

example : guarded grammar false (Form.many (owner := .file) .here) = false := by decide
example : guarded grammar false (Form.look (owner := .type) (.ref .type)) = false := by decide
example : guarded grammar true (Form.ref (owner := .type) .type_assertion) = false := by decide

theorem run_settled {src : Source} {depth : Nat} {r : Rule} {ctx : Context} {p : Nat}
    (hg : (grammar r).isSome = true) (hp : p ≤ src.length)
    (hd : weight src.length p r < depth) :
    Settled src.length p (strict r) (run grammar src depth r ctx p) := by
  induction depth generalizing r ctx p with
  | zero => exact False.elim (Nat.not_lt_zero _ hd)
  | succ n ih =>
    obtain ⟨body, hb⟩ := Option.isSome_iff_exists.mp hg
    have hc := grammar_checked r
    rw [checked, hb] at hc
    obtain ⟨ha, hx⟩ := Bool.and_eq_true_iff.mp hc
    simp only [run, hb]
    apply Settled.weaken (a := advances body)
    · apply eval_settled _ ctx body ha (Nat.le_refl p) hp (by simp)
      intro s c q hs hle hq h
      exact ih hs hq (Nat.lt_of_lt_of_le (weight_lt hle hq h) (Nat.le_of_lt_succ hd))
    · intro he
      simpa [he] using hx

theorem run_progress {src : Source} {depth : Nat} {r : Rule} {ctx : Context} {p q : Nat}
    {v : Value r} {tr : Derivation} (hs : strict r = true) (hp : p ≤ src.length)
    (h : run grammar src depth r ctx p = .hit v q tr) : p < q ∧ q ≤ src.length := by
  have hg : (grammar r).isSome = true := by
    cases hb : grammar r with
    | some => rfl
    | none => cases depth <;> simp [run, hb] at h
  have hn : run grammar src depth r ctx p ≠ .fail .exhausted := by simp [h]
  have hd : depth ≤ depth + weight src.length p r + 1 :=
    Nat.le_succ_of_le (Nat.le_add_right _ _)
  have ok := run_settled (src := src) (ctx := ctx) hg hp
    (Nat.lt_succ_of_le (Nat.le_add_left _ depth))
  rw [run_mono hd hn, h] at ok
  exact ⟨ok.2.2 hs, ok.2.1⟩

def fuel (src : Source) : Nat := (src.length + 1) * 10

def Finished : Reply Node → Prop
  | .hit .. | .fail (.lexical _) | .fail (.syntaxError _) => True
  | .fail _ => False

theorem fuel_enough (src : Source) (mode : Mode) (depth : Nat) (hd : fuel src ≤ depth) :
    Finished (parse src mode depth) := by
  have hw := Nat.lt_of_lt_of_le (weight_bound src.length 0 .file) hd
  have h := run_settled (src := src) (ctx := (.root mode)) (by decide +kernel) (Nat.zero_le _) hw
  rw [parse]
  split
  · trivial
  rw [runFile]
  cases hr : run grammar src depth .file (.root mode) 0 with
  | fail reason =>
    rw [hr] at h
    cases reason <;> exact h
  | hit statements q trace =>
    simp only
    cases scan src q .normal mode with
    | error => trivial
    | ok t =>
      by_cases ht : t.kind = .eof
      · simp [ht, finishFile]
        split <;> trivial
      · simp [ht, Finished]

def parseFile (src : Source) (mode : Mode) : Reply Node :=
  parse src mode (fuel src)

theorem parseFile_finished (src : Source) (mode : Mode) : Finished (parseFile src mode) :=
  fuel_enough src mode _ (Nat.le_refl _)

theorem parse_outcome (src : Source) (mode : Mode) (depth : Nat) :
    parse src mode depth = .fail .exhausted ∨ parse src mode depth = parseFile src mode := by
  by_cases he : parse src mode depth = .fail .exhausted
  · exact .inl he
  right
  rcases Nat.le_total depth (fuel src) with h | h
  · exact (parse_mono h he).symm
  · apply parse_mono h
    intro hbad
    have hf := parseFile_finished src mode
    rw [parseFile, hbad] at hf
    exact hf

theorem parseFile_rebuild {src : Source} {mode : Mode} {tree : Node} {next : Nat}
    {trace : Derivation} (h : parseFile src mode = .hit tree next trace) :
    Spec.TypeScript.rebuild src trace.tokens = src :=
  parse_rebuild h

end Spec.TypeScript.Initial
