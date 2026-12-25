import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullLeaves
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.AssertsPredicateRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_predicate

open Spec.TypeScript

private theorem allowed_eq (ctx : Initial.Context) (k : token.TokenKind) :
    allowed (full.project ctx) k = ok (Full.assertionNameAllowed ctx (specTokenKind k)) := by
  simp only [allowed, arrow_probe.name_eq, Std.bind_ok, Full.assertionNameAllowed, Full.arrowName,
    kind_eq, show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
  by_cases hk : specTokenKind k = .privateIdentifier <;>
    cases Initial.NameRole.ordinary.accepts (specTokenKind k) <;>
    cases ctx.permitsReference (specTokenKind k) <;> cases hp : ctx.flags.typeProbe <;>
    simp [full.project, hp, hk]

private theorem assertion_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    assertion_name src s q ⦃ r t => full.NodePost src.spec s r t
      (Full.assertionNameReply src.spec ctx q.pos.val q.depth.val) ⦄ := by
  rw [assertion_name, Full.assertionNameReply]
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hs⟩
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, hc, allowed_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.assertionNameAllowed ctx (specTokenKind x.kind) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | true =>
      simp only [↓reduceIte]
      step with primary.read_identifier_reference_spec src s q ctx hm hc h h32 as ⟨r, t, e⟩
      obtain ⟨ext, post⟩ := e
      cases r with
      | Ok p =>
        obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
        rw [hit, WP.spec_ok]
        exact ⟨ext, v, stop, tr, rfl, rel, tokens⟩
      | Err e =>
        cases e
        case Miss =>
          rw [post.2, Initial.choiceReply]
          apply WP.spec_mono (primary.read_private_name_spec src t q ctx
            (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32)
          rintro ⟨r, u⟩ result
          exact full.Post.retry ext post.1 result
        all_goals
          rw [WP.spec_ok]
          refine ⟨ext, ?_⟩
        case TooLarge => exact post
        all_goals rw [post]; rfl

def subjects (src : Full.Read.Input) (ctx : Initial.Context) (pos d : Nat) (assertion : Bool) :=
  Full.predicateSubject (Full.Read.run Full.grammar src d .this_type ctx pos)
    (if assertion then Full.assertionNameReply src ctx pos d
     else Full.Read.run Full.grammar src d .identifier_reference ctx pos)

abbrev SubjectRel (src : Source) (t : full.Parser) (p : full.Parsed) (a : String × Full.Node) :=
  full.NodeRel src t p a.2

private theorem named_post {src : Source} {s t : full.Parser}
    {r : core.result.Result full.Parsed error.ParseError} {a : Initial.Reply Full.Node}
    (post : full.NodePost src s r t a) :
    full.Post (SubjectRel src) s r t (Full.predicateLabel "name" a) := by
  obtain ⟨ext, post⟩ := post
  refine ⟨ext, ?_⟩
  cases r with
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    rw [hit]
    exact ⟨("name", v), stop, tr, rfl, rel, tokens⟩
  | Err e =>
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl

theorem subject_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (assertion : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    subject src s q assertion ⦃ r t => full.Post (SubjectRel src.spec) s r t
      (subjects src.spec ctx q.pos.val q.depth.val assertion) ⦄ := by
  rw [subject, subjects, Full.predicateSubject]
  step with type_word.read_this_type_spec src s q ctx hm hc h h32 as ⟨r, t, e⟩
  obtain ⟨ext, post⟩ := e
  cases r with
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    rw [hit, WP.spec_ok]
    exact ⟨ext, ("this", v), stop, tr, rfl, rel, tokens⟩
  | Err e =>
    cases e
    case Miss =>
      have mode := hm.trans (congrArg specMode ext.1.symm)
      rw [post.2, Full.predicateLabel, Initial.choiceReply]
      cases assertion with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (primary.read_identifier_reference_spec src t q ctx mode hc ext.2.1 h32)
        rintro ⟨r, u⟩ result
        exact named_post (full.Post.retry ext post.1 result)
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_mono (assertion_name_spec src t q ctx mode hc ext.2.1 h32)
        rintro ⟨r, u⟩ result
        exact named_post (full.Post.retry ext post.1 result)
    all_goals
      rw [WP.spec_ok]
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl

theorem subject_progress {src : Full.Read.Input} {ctx : Initial.Context} {pos d stop : Nat}
    {v : String × Full.Node} {tr : Initial.Derivation} (le : pos ≤ src.length)
    (hit : subjects src ctx pos d true = .hit v stop tr) : pos ≤ stop := by
  simp only [subjects, Full.predicateSubject, ↓reduceIte] at hit
  cases ht : Full.Read.run Full.grammar src d .this_type ctx pos with
  | hit =>
    rw [ht] at hit
    cases hit
    exact (Full.Read.run_progress Full.grammar_checked (r := .this_type) rfl le ht).1.le
  | fail why =>
    rw [ht] at hit
    cases why <;> try cases hit
    change Full.predicateLabel "name" (Full.assertionNameReply src ctx pos d) = _ at hit
    cases hname : Full.assertionNameReply src ctx pos d with
    | fail => rw [hname] at hit; cases hit
    | hit =>
      rw [hname] at hit
      cases hit
      unfold Full.assertionNameReply at hname
      split at hname
      · contradiction
      split at hname
      case isFalse => contradiction
      cases ref : Full.Read.run Full.grammar src d .identifier_reference ctx pos with
      | hit =>
        rw [ref] at hname
        cases hname
        exact (Full.Read.run_progress Full.grammar_checked (r := .identifier_reference)
          rfl le ref).1.le
      | fail reason =>
        rw [ref] at hname
        cases reason <;> try contradiction
        exact (Full.Read.run_progress Full.grammar_checked (r := .private_name)
          rfl le hname).1.le

theorem subject_advance {src : Full.Read.Input} {ctx : Initial.Context} {pos d stop : Nat}
    {v : String × Full.Node} {tr : Initial.Derivation} {assertion : Bool}
    (hit : subjects src ctx pos d assertion = .hit v stop tr) : pos ≤ stop := by
  have le : pos ≤ src.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | error =>
        rw [subjects, Full.Read.run_this_type, Full.Read.thisTypeReply, hs] at hit
        cases hit
      | ok =>
        have bounds := (reader.scan_valid hs).1.1.bounds
        exact bounds.1.trans bounds.2
  cases assertion with
  | true => exact subject_progress le hit
  | false =>
    simp only [subjects, Full.predicateSubject, Bool.false_eq_true, ↓reduceIte] at hit
    cases ht : Full.Read.run Full.grammar src d .this_type ctx pos with
    | hit =>
      rw [ht] at hit
      cases hit
      exact (Full.Read.run_progress Full.grammar_checked (r := .this_type) rfl le ht).1.le
    | fail why =>
      rw [ht] at hit
      cases why <;> try cases hit
      change Full.predicateLabel "name"
        (Full.Read.run Full.grammar src d .identifier_reference ctx pos) = _ at hit
      cases ref : Full.Read.run Full.grammar src d .identifier_reference ctx pos with
      | fail => rw [ref] at hit; cases hit
      | hit =>
        rw [ref] at hit
        cases hit
        exact (Full.Read.run_progress Full.grammar_checked (r := .identifier_reference)
          rfl le ref).1.le

end seedbed_typescript.parser.driver.type_predicate
