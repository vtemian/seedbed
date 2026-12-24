import Proofs.TypeScript.Check.FullChoiceHeritageCheckMarks
import Proofs.TypeScript.Check.FullTupleMember
import Proofs.TypeScript.Check.FullChoiceAngleListBody
import Proofs.TypeScript.Check.FullNameChain
import Spec.TypeScript.Full.CheckHeritageSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.heritage_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Found := Reports Full.ChoiceHeritageCheck.group

theorem clause_eq (tag : Tag) : is_clause tag = ok (tag.view == .heritageClause) := by
  cases tag <;> rfl

theorem interface_eq (tag : Tag) : interface tag = ok (tag.view == .interfaceDeclaration) := by
  cases tag <;> rfl

private theorem extends_eq (k : token.TokenKind) :
    extends_token k = ok (specTokenKind k == .kwExtends) := by
  cases k <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem off (bad : n.kind ≠ .heritageClause) : Full.Heritage.keyword n = none := by
  obtain ⟨s, k, fs, flags⟩ := n
  change k ≠ .heritageClause at bad
  cases k <;> first | contradiction | rfl

theorem keyword_spec {tag : Tag} (all : Complete src x) (incoming : At src x h n)
    (ht : tag.view = n.kind) :
    keyword x h tag ⦃ r => r = Full.Heritage.keyword n ⦄ := by
  simp only [keyword, clause_eq, ht, Std.bind_ok, beq_iff_eq]
  by_cases on : n.kind = .heritageClause
  · simp only [ite_eq_left on]
    obtain ⟨span, kind, fs, flags⟩ := n
    change kind = .heritageClause at on
    subst kind
    cases fs with
    | token t valid tail =>
      apply WP.spec_bind (all.fields incoming 0#usize)
      intro entry relation
      change Read src x entry (some ⟨"token", .token (some t)⟩) at relation
      cases relation with
      | cell _ val =>
        obtain ⟨word, eq, decoded⟩ := tuple.token_value val
        simp only [eq, extends_eq, decoded, Std.bind_ok]
        exact (WP.spec_ok _).mpr rfl
  · simp only [ite_eq_right on, off on]
    exact (WP.spec_ok _).mpr rfl

def Prior.view (x : Prior) : Full.Heritage.Prior := ⟨x.any, x.repeated⟩

private theorem remember_spec {tag : Tag} (all : Complete src x)
    (incoming : At src x h n) (ht : tag.view = n.kind) (word : Bool) (seen : Prior) :
    remember x h tag word seen ⦃ r => r.view = Full.Heritage.add word seen.view n ⦄ := by
  rw [remember, Full.Heritage.add]
  apply WP.spec_bind (keyword_spec all incoming ht)
  rintro _ rfl
  obtain ⟨any, rep⟩ := seen
  cases Full.Heritage.keyword n with
  | none => cases rep <;> exact (WP.spec_ok _).mpr rfl
  | some k => cases rep <;> cases k <;> cases word <;> exact (WP.spec_ok _).mpr rfl

private def scanLoop (x : SourceFile) (h : Handle) (slot start : Usize) (word : Bool) :
    ListLoop Prior Prior where
  run i st := earlier_clauses_loop i x h start word st slot
  done _ st := ok st
  body i st k := do
    let found ← header x k
    match found with
    | none => ok st
    | some info =>
      if info.span.start ≥ start then ok st else
        let next ← remember x k info.tag word st
        let j ← i + 1#usize
        earlier_clauses_loop j x h start word next slot

private theorem unroll (x : SourceFile) (h : Handle) (slot start : Usize) (word : Bool) :
    (scanLoop x h slot start word).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [earlier_clauses_loop]
  rfl

theorem earlier_clauses_spec (all : Complete src x) (incoming : At src x h n)
    (start : Usize) (word : Bool) :
    earlier_clauses x h start word ⦃ r => r.view =
      Full.Heritage.prior start.val word Full.Heritage.empty
        (n.childrenAt "heritageClauses") ⦄ := by
  rw [earlier_clauses]
  apply WP.spec_bind (roles.locate_spec (key := 67#usize) (role := "heritageClauses")
    all incoming rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1, Full.Heritage.prior_nil]
    exact (WP.spec_ok _).mpr rfl
  | @some slot pos =>
    let goal := Full.Heritage.prior start.val word Full.Heritage.empty
      (n.childrenAt "heritageClauses")
    refine ListLoop.correct (scanLoop x h slot start word) all incoming pos
      (unroll x h slot start word)
      (fun _ st xs => Full.Heritage.prior start.val word st.view xs = goal)
      (fun r => r.view = goal) ?_ ?_ 0#usize ⟨false,false⟩ rfl
    · intro i st eq
      rw [Full.Heritage.prior_nil] at eq
      exact (WP.spec_ok _).mpr eq
    · intro i st k v vs eq present room again
      rw [Full.Heritage.prior_cons] at eq
      simp only [scanLoop]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      have byte : info.span.start.val = v.span.start := congrArg Span.start hdr.span
      dsimp only
      split
      · rw [ite_eq_right (show ¬ v.span.start < start.val by rw [← byte]; scalar_tac)] at eq
        exact (WP.spec_ok _).mpr eq
      · rw [ite_eq_left (show v.span.start < start.val by rw [← byte]; scalar_tac)] at eq
        apply WP.spec_bind (remember_spec all present hdr.tag word st)
        intro next updated
        step as ⟨j, move⟩
        exact again j next move (by change Full.Heritage.prior start.val word next.view vs = goal; rwa [updated])

end seedbed_typescript.check.heritage_check
