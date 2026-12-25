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

def Form.read (src : Full.Read.Input) (ctx : Initial.Context) (pos : Nat) : Form → Initial.Reply Token
  | .Container => Full.jsxLeft src ctx pos false
  | .Child => Full.jsxLeft src ctx pos true
  | .Attribute => Full.importToken src ctx pos .leftBrace

private theorem read_eq (src : Full.Read.Input) (ctx : Initial.Context) (pos : Nat) (f : Form) :
    f.read src ctx pos = match Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos (f.goal ctx) with
      | .error e => .fail (.lexical e)
      | .ok t => if t.kind = .leftBrace then
            if (f.goal ctx == .jsxChild && Full.jsxDotsAhead src ctx t.span.stop != f.isChild) then
              .fail .miss else .hit t t.span.stop {tokens := [t]}
          else .fail .miss := by
  cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos (f.goal ctx) with
  | error =>
    cases f <;> simp only [Form.goal] at hs <;>
      simp [-Initial.Doc.scan_child, Form.read, Full.jsxLeft, Full.jsxToken, Full.importToken, hs, Initial.bindReply]
  | ok t =>
    by_cases brace : t.kind = .leftBrace <;> cases f <;> simp only [Form.goal] at hs <;>
      simp [-Initial.Doc.scan_child, Form.read, Full.jsxLeft, Full.jsxToken, Full.importToken, hs, brace,
        Form.goal, Form.isChild, Full.import_bind_hit]
    all_goals first | rfl | split <;> rfl

theorem Form.read_child {src : Full.Read.Input} {ctx : Initial.Context} {pos stop : Nat} {left : Token}
    {tr : Initial.Derivation} (hit : Form.read src ctx pos .Child = .hit left stop tr) :
    ∃ dots, Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok dots ∧ dots.kind = .ellipsis := by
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

private theorem accepts_eq (src : reader.Input) [src.Fresh] (s : full.Parser) (pos : Usize) (f : Form)
    (ctx : Initial.Context) (goal : token.Goal)
    (hm : ctx.mode = specMode s.mode) (eq : specGoal goal = f.goal ctx) :
    accepts src s pos f goal = ok (!(f.goal ctx == .jsxChild &&
      Full.jsxDotsAhead src.spec ctx pos.val != f.isChild)) := by
  obtain ⟨word, scan, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal s.mode)
  simp only [specGoal, ← hm] at hs
  rw [← eq, Full.jsxDotsAhead, ← hs]
  cases f <;> cases goal <;> simp [accepts, specGoal, Form.goal] at eq ⊢
  all_goals
    cases word with
    | Err => simp [scan, specScan, Form.isChild]
    | Ok item =>
      by_cases dots : specTokenKind item.kind = .ellipsis <;>
        simp [scan, kind_eq, specScan, Form.isChild, specToken, dots,
          show specTokenKind .Ellipsis = .ellipsis by rfl]

private theorem chosen {α : Type} {x : Result α} {v : α}
    (eq : x = ok v) : x ⦃ z => z = v ⦄ := by
  rw [eq, WP.spec_ok]

theorem left_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (form : Form)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) :
    left src s q form ⦃ r out => full.Post (import_token.Rel src.spec q.pos.val) s r out
      (form.read src.spec ctx q.pos.val) ⦄ := by
  obtain ⟨g, eq, hg⟩ : ∃ goal, (match (generalizing := false) form with
    | .Container => do
      let g ← jsx_delimiter.entry_goal q.context.jsx_entry
      ok (q, g)
    | .Attribute => ok (q, token.Goal.Normal)
    | .Child => ok (q, token.Goal.JsxChild)) = ok (q, goal) ∧ specGoal goal = form.goal ctx := by
    cases form with
    | Container =>
      obtain ⟨g, hg, he⟩ := jsx_delimiter.entry_goal_eq ctx.flags.jsxEntry
      refine ⟨g, ?_, he⟩
      simp [hc, full.project, hg]
    | Attribute | Child => exact ⟨_, rfl, rfl⟩
  unfold left
  apply WP.spec_bind (chosen eq)
  rintro _ rfl
  rw [read_eq]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos g s.mode)
  intro x hs
  rw [hg, ← hm] at hs
  rw [← hs]
  cases x with
  | Err => erw [WP.spec_ok]; exact ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds
    have low := (reader.scanned_bounds (x := x) hs.symm).1
    simp only [specScan, kind_eq, Std.bind_ok, show specTokenKind .LeftBrace = .leftBrace by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl, decide_eq_true_eq,
      show (specToken x).span.stop = x.span.stop.val by rfl]
    by_cases brace : specTokenKind x.kind = .leftBrace
    case neg =>
      simp [brace]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left brace, accepts_eq src s x.span.stop form ctx g hm hg, Std.bind_ok]
    cases (form.goal ctx == .jsxChild &&
        Full.jsxDotsAhead src.spec ctx x.span.stop.val != form.isChild)
    case true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.append_log hv ht, _, _, _, rfl, ⟨rfl, rfl, low, bounds⟩, by simp [ht]⟩

end seedbed_typescript.parser.driver.jsx_box
