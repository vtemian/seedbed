import Proofs.TypeScript.Parser.FullSpecifierPart
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.specifier

open Spec.TypeScript

theorem valid_target_eq (ctx : Initial.Context) (x : token.Token) :
    valid_target (full.project ctx) x.kind =
      ok ((specToken x).kind == .privateIdentifier || Full.typeParameterName ctx (specToken x)) := by
  have toEq {m : Result Bool} {v : Bool} (h : m ⦃ r => r = v ⦄) : m = ok v := by
    cases m <;> simp_all
  have role : name_role.NameRole.Ordinary.accepts x.kind =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind x.kind)) :=
    toEq (name_role.NameRole.accepts_spec .Ordinary x.kind)
  have eq (a b : TokenKind) : decide (a = b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [valid_target, role, primary.permits_reference_eq, Full.typeParameterName,
    kind_eq, Std.bind_ok, eq, show specTokenKind x.kind = (specToken x).kind by rfl,
    show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
  cases ((specToken x).kind == .privateIdentifier) <;>
    cases Initial.NameRole.ordinary.accepts (specToken x).kind <;> simp

private theorem issue_eq (ctx : Initial.Context) (importing : Bool) {x : token.Token}
    {v : Full.Specifier} (ht : specToken x = v.token) :
    Full.Specifier.issue importing ctx v =
      if importing then
        if (specToken x).kind == .privateIdentifier || Full.typeParameterName ctx (specToken x) then
          none
        else some x.span.start.val
      else none := by
  rw [Full.Specifier.issue, ← ht, show (specToken x).span.start = x.span.start.val by rfl]
  by_cases hk : (specToken x).kind = .privateIdentifier
  · simp [hk]
  cases importing <;> cases Full.typeParameterName ctx (specToken x) <;> simp [hk]

theorem publish_spec {src : Source} {s t : full.Parser} {p : Part} {v : Full.Specifier}
    {stop : Nat} {tr : Initial.Derivation} (ctx : Initial.Context) (importing : Bool)
    (ext : full.Extends s t) (h32 : U32.max < Usize.max) (rel : PartRel src t p v stop)
    (bounds : v.start ≤ stop ∧ stop ≤ src.length)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    publish t (full.project ctx) importing p ⦃ r out => full.NodePost src s r out
      (Full.specifierFinish ctx importing (.hit v stop tr)) ⦄ := by
  obtain ⟨start, typed, key, word, rfl, hs, child⟩ := rel
  change specToken p.token = v.token at word
  change v.«name».span = specSpan p.«name».span at hs
  change full.Means src t p.«name».id v.«name» at child
  unfold full.Means at child
  rw [← start] at bounds
  rw [Full.specifierFinish, issue_eq ctx importing word]
  cases importing <;> simp only [publish, valid_target_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  case' true =>
    cases ((specToken p.token).kind == .privateIdentifier || Full.typeParameterName ctx (specToken p.token))
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨ext, rfl⟩
    simp only [↓reduceIte]
  all_goals
    simp only [Full.Specifier.build, ← start, hs, Bool.false_eq_true, ↓reduceIte]
    refine full.push_node_spec ext h32 ?_ rfl tokens
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [typed, key, child]
    rfl

end seedbed_typescript.parser.specifier
