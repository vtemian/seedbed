import Proofs.TypeScript.Parser.FullJsxWordPush
import Proofs.TypeScript.Parser.NameRole
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_word

open Spec.TypeScript

def WordPost (s : full.Parser) (r : core.result.Result token.Token error.ParseError)
    (answer : Initial.Reply Token) : Prop :=
  match r with
  | .Err e => ∃ reason, answer = .fail reason ∧
      full.FailurePost (B := Full.Node) s s e (.fail reason)
  | .Ok x => answer = .hit (specToken x) x.span.stop.val { tokens := [specToken x] }

theorem jsx_identifier_spec (src : Slice U8) (s : full.Parser) (pos : Usize) (required : Bool) :
    jsx_identifier src pos s.mode required ⦃ r => WordPost s r
      (Full.jsxWordReply required (Initial.scan (specSource src) pos.val .jsxTag (specMode s.mode))) ⦄ := by
  unfold jsx_identifier
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.lexical (specLexError e), rfl, rfl⟩
  | Ok x =>
    step with name_role.NameRole.accepts_spec .Property x.kind as ⟨allow, ha⟩
    change allow = Initial.NameRole.property.accepts (specToken x).kind at ha
    simp only [specScan, Full.jsxWordReply, ← ha,
      show (specToken x).flags.fixed = x.flags.fixed by rfl,
      show (specToken x).flags.braced = x.flags.braced by rfl]
    cases allow
    · cases required <;> simp
      · exact ⟨.miss, rfl, rfl, rfl⟩
      · exact ⟨.syntaxError x.span.start.val, rfl, rfl⟩
    · cases hf : x.flags.fixed <;> cases hb : x.flags.braced <;> simp [hf, hb]
      · rfl
      all_goals exact ⟨.syntaxError x.span.start.val, rfl, rfl⟩

theorem parse_jsx_namespaced_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_namespaced_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_namespaced_name ctx q.pos.val) ⦄ := by
  unfold parse_jsx_namespaced_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.run_jsx_namespaced_name, Full.jsxNamespacedNameReply]
    rcases s with ⟨mode, log, nodes⟩
    cases mode with
    | Ts =>
      have off : ctx.mode ≠ .tsx := by rw [hm]; exact (by decide : Mode.ts ≠ .tsx)
      simp only [ite_eq_right off, Std.bind_ok, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    | Tsx =>
      let s : full.Parser := ⟨.Tsx, log, nodes⟩
      have on : ctx.mode = .tsx := hm
      rw [ite_eq_left on, hm, hc]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      step with jsx_identifier_spec src s q.pos false as ⟨r, hr⟩
      cases r with
      | Err e =>
        obtain ⟨_, he, post⟩ := hr
        simp [he, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, post⟩
      | Ok first =>
        simp only [WordPost] at hr
        have hs := (Full.jsxWordReply_hit hr).1
        simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step as ⟨item, hi⟩
        simp only [specGoal] at hi
        rw [show (specToken first).span.stop = first.span.stop.val by rfl, ← hi]
        cases item with
        | Err e =>
          rw [WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        | Ok colon =>
          simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
            show specTokenKind .Colon = .colon by rfl,
            show specTokenKind colon.kind = (specToken colon).kind by rfl]
          by_cases hk : (specToken colon).kind = .colon
          case neg =>
            simp only [ite_eq_right hk, WP.spec_ok]
            exact ⟨.refl h, rfl, rfl⟩
          simp only [ite_eq_left hk, show (specToken colon).span.stop = colon.span.stop.val by rfl]
          step with jsx_identifier_spec src s colon.span.stop true as ⟨r, ht⟩
          cases r with
          | Err e =>
            obtain ⟨_, he, post⟩ := ht
            simp [he, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            exact ⟨.refl h, post⟩
          | Ok last =>
            simp only [WordPost] at ht
            simp only [ht, Std.bind_ok]
            refine namespace_pair_spec (ctx := ctx) (ns := first) (colon := colon) (localName := last)
              h h32 ?_ ?_ ?_
            · rw [hm]; exact hs
            · rw [hm]; exact hi.symm
            · rw [hm]; exact (Full.jsxWordReply_hit ht).1

end seedbed_typescript.parser.jsx_word
