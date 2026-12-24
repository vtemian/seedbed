import Proofs.TypeScript.Parser.ParserInput
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
import Proofs.TypeScript.Lexical.Scan
import Spec.TypeScript.JSDocExpand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def Reader.spec (d : Reader) : Initial.Doc.Reader :=
  ⟨specMode d.mode, d.entry.map (·.val)⟩

def Packet.spec (p : Packet) : Initial.Doc.Packet :=
  ⟨p.star.map specToken, specToken p.raw⟩

def Packet.logical (p : Packet) : Token := p.spec.logical

private theorem break_eq (x : token.Token) :
    x.preceding_line_break = ok (specToken x).precedingLineBreak := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (token.Token.preceding_line_break_spec x)
  exact eq

@[step]
theorem Reader.star_spec (d : Reader) (src : Slice U8) (pos : Usize) :
    d.star src pos ⦃ t => t.map specToken = d.spec.star (specSource src) pos.val ⦄ := by
  rcases d with ⟨mode, _ | entry⟩
  · rw [Reader.star, WP.spec_ok]
    rfl
  simp only [Reader.star, Reader.spec, Option.map_some, Initial.Doc.Reader.star]
  split
  next =>
    rw [ite_eq_left (show entry.val < pos.val by scalar_tac)]
    apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
    intro got hg
    simp only [specGoal] at hg
    rw [← hg]
    cases got with
    | Err => rw [WP.spec_ok]; rfl
    | Ok item =>
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, Initial.Doc.takeStar,
        show specTokenKind .Star = .star by rfl,
        show specTokenKind item.kind = (specToken item).kind by rfl]
      by_cases hk : (specToken item).kind = .star
      · simp only [hk, ↓reduceIte, true_and, break_eq, Std.bind_ok]
        cases (specToken item).precedingLineBreak <;> simp
      · simp [hk]
  next =>
    rw [ite_eq_right (show ¬entry.val < pos.val by scalar_tac), WP.spec_ok]
    rfl

private theorem prefix_spec (d : Reader) (src : Slice U8) (pos : Usize) (goal : token.Goal) :
    (if decide (specGoal goal = .jsxChild) then ok none else d.star src pos) ⦃ opt =>
      opt.map specToken = if specGoal goal = .jsxChild then none else
        d.spec.star (specSource src) pos.val ⦄ := by
  by_cases h : specGoal goal = .jsxChild
  · simp [h]
  simpa only [h, decide_false, Bool.false_eq_true, ↓reduceIte] using Reader.star_spec d src pos

@[step]
theorem Reader.read_spec (d : Reader) (src : Slice U8) (pos : Usize) (goal : token.Goal) :
    d.read src pos goal ⦃ out =>
      specLex Packet.spec out = d.spec.read (specSource src) pos.val (specGoal goal) ⦄ := by
  unfold Reader.read Initial.Doc.Reader.read
  apply WP.spec_bind (Pₘ := fun b => b = decide (specGoal goal = .jsxChild))
  · cases goal <;> rw [WP.spec_ok] <;> rfl
  rintro _ rfl
  apply WP.spec_bind (prefix_spec d src pos goal)
  intro star hs
  rw [← hs]
  let cursor := match star with | none => pos | some t => t.span.stop
  obtain ⟨raw, eq, hit⟩ := file.result_of_spec (scanner.scan_correct src cursor goal d.mode)
  have shifted : Initial.Doc.shifted pos.val (star.map specToken) = cursor.val := by
    cases star <;> rfl
  dsimp only
  rw [shifted, show d.spec.mode = specMode d.mode by rfl, ← hit]
  cases star <;> cases raw <;> dsimp only [cursor] at eq <;>
    simp [eq, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Packet.spec, Initial.Doc.finish, specScan]

end seedbed_typescript.parser.reader
