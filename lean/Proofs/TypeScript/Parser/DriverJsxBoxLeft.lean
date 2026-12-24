import Proofs.TypeScript.Parser.DriverJsxBoxClose
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_box

open Spec.TypeScript

def Form.goal (ctx : Initial.Context) : Form → Goal
  | .Container => ctx.flags.jsxEntry.goal
  | .Child => .jsxChild
  | .Attribute => .normal

def Form.isChild : Form → Bool
  | .Child => true
  | _ => false

def Form.read (src : Source) (ctx : Initial.Context) (pos : Nat) : Form → Initial.Reply Token
  | .Container => Full.jsxLeft src ctx pos false
  | .Child => Full.jsxLeft src ctx pos true
  | .Attribute => Full.importToken src ctx pos .leftBrace

private theorem read_eq (src : Source) (ctx : Initial.Context) (pos : Nat) (f : Form) :
    f.read src ctx pos = match Initial.scan src pos (f.goal ctx) ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => if t.kind = .leftBrace then
            if (f.goal ctx == .jsxChild && Full.jsxDotsAhead src ctx t.span.stop != f.isChild) then
              .fail .miss else .hit t t.span.stop {tokens := [t]}
          else .fail .miss := by
  cases f <;> simp only [Form.read, Form.goal, Form.isChild, Full.jsxLeft, Full.jsxToken,
    Full.importToken, ↓reduceIte]
  all_goals split <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> rfl

theorem Form.read_child {src : Source} {ctx : Initial.Context} {pos stop : Nat} {left : Token}
    {tr : Initial.Derivation} (hit : Form.read src ctx pos .Child = .hit left stop tr) :
    ∃ dots, Initial.scan src stop .normal ctx.mode = .ok dots ∧ dots.kind = .ellipsis := by
  rw [read_eq] at hit
  split at hit
  · contradiction
  split at hit
  next =>
    split at hit
    · contradiction
    next cond =>
      cases hit
      simp only [Form.goal, Form.isChild, Full.jsxDotsAhead] at cond
      split at cond
      · contradiction
      next dots eq => exact ⟨dots, eq, by simpa using cond⟩
  next => contradiction

private theorem accepts_eq (src : Slice U8) (s : full.Parser) (pos : Usize) (f : Form)
    (ctx : Initial.Context) (goal : token.Goal)
    (hm : ctx.mode = specMode s.mode) (eq : specGoal goal = f.goal ctx) :
    accepts src s pos f goal = ok (!(f.goal ctx == .jsxChild &&
      Full.jsxDotsAhead (specSource src) ctx pos.val != f.isChild)) := by
  obtain ⟨word, scan, hs⟩ := file.result_of_spec (scanner.scan_correct src pos .Normal s.mode)
  simp only [specGoal, ← hm] at hs
  rw [← eq, Full.jsxDotsAhead, ← hs]
  cases goal <;> try rfl
  cases f <;> cases word <;>
    simp [accepts, scan, kind_eq, specScan, specGoal, Form.goal, Form.isChild, specToken,
      show specTokenKind .Ellipsis = .ellipsis by rfl] at *

theorem left_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (form : Form)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) :
    left src s q form ⦃ r out => full.Post (import_token.Rel (specSource src) q.pos.val) s r out
      (form.read (specSource src) ctx q.pos.val) ⦄ := by
  obtain ⟨g, eq, hg⟩ : ∃ goal, (match form with
    | .Container => jsx_delimiter.entry_goal q.context.jsx_entry
    | .Attribute => ok token.Goal.Normal
    | .Child => ok token.Goal.JsxChild) = ok goal ∧ specGoal goal = form.goal ctx := by
    cases form with
    | Container => rw [hc]; exact jsx_delimiter.entry_goal_eq ctx.flags.jsxEntry
    | Attribute | Child => exact ⟨_, rfl, rfl⟩
  unfold left
  rw [eq, Std.bind_ok, read_eq]
  apply WP.spec_bind (scanner.scan_correct src q.pos g s.mode)
  intro x hs
  rw [hg, ← hm] at hs
  rw [← hs]
  cases x with
  | Err => erw [WP.spec_ok]; exact ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    have low := (primary.scanned_bounds (x := x) hs.symm).1
    simp only [specScan, kind_eq, Std.bind_ok, show specTokenKind .LeftBrace = .leftBrace by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl, decide_eq_true_eq,
      show (specToken x).span.stop = x.span.stop.val by rfl]
    by_cases brace : specTokenKind x.kind = .leftBrace
    case neg =>
      simp [brace]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left brace, accepts_eq src s x.span.stop form ctx g hm hg, Std.bind_ok,
      Bool.not_not]
    split
    · rw [WP.spec_ok]; exact ⟨.refl h, rfl, rfl⟩
    step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.append_log hv ht, _, _, _, rfl, ⟨rfl, rfl, low, bounds⟩, by simp [ht]⟩

end seedbed_typescript.parser.driver.jsx_box
