import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverControlRequest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.control

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

def Gate.allow (gate : Gate) (k : TokenKind) : Bool :=
  match gate with
  | .Brace => k == .leftBrace
  | .End => Full.clauseEnd k
  | .Handler caught => caught || k == .kwFinally

private theorem accepts_spec (gate : Gate) (k : token.TokenKind) :
    accepts gate k = ok (gate.allow (specTokenKind k)) := by
  cases gate with
  | End => cases k <;> rfl
  | Brace =>
    simp only [accepts, Gate.allow, kind_eq]
    congr 1
  | Handler caught =>
    cases caught
    · simp only [accepts, Gate.allow, kind_eq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      congr 1
    · rfl

def Checked (pos : Nat) (ans : Initial.Reply Unit) :
    core.result.Result Unit error.ParseError → Prop
  | .Ok _ => ans = .hit () pos {}
  | .Err (.Lexical e) => ans = .fail (.lexical (specLexError e))
  | .Err (.SyntaxError p) => ans = .fail (.syntaxError p.val)
  | .Err _ => False

theorem check_spec (src : reader.Input) [src.Fresh] (t : full.Parser) (p : Usize) (gate : Gate)
    (ctx : Initial.Context) (hm : ctx.mode = specMode t.mode) :
    check src t p gate ⦃ r => Checked p.val
      (Full.controlCheck src.spec ctx p.val gate.allow) r ⦄ := by
  rw [check, Full.controlCheck, hm]
  step with reader.scan_doc_spec src p .Normal t.mode as ⟨item, eq⟩
  simp only [specGoal] at eq
  rw [← eq]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok x =>
    simp only [specScan, accepts_spec, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases gate.allow (specTokenKind x.kind) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

theorem Ready.gate_spec [src.Fresh] (h : Ready src s t lead ctx first) (gate : Gate)
    (go : Result Step) (next : Nat → Initial.Reply Full.Node)
    (cont : go ⦃ k => Goal src s lead first (next lead.q.pos.val) k t ⦄) :
    (do
      let r ← check src t lead.q.pos gate
      match r with
      | .Ok _ => go
      | .Err e => failed e) ⦃ k =>
        Goal src s lead first (Initial.bindReply
          (Full.controlCheck src.spec ctx lead.q.pos.val gate.allow)
          (fun _ q => next q)) k t ⦄ := by
  apply WP.spec_bind (check_spec src t lead.q.pos gate ctx h.mode)
  intro r he
  cases r with
  | Ok =>
    simp only [Checked] at he
    rw [he, Initial.bindReply_pure]
    exact cont
  | Err e =>
    cases e <;> simp only [Checked] at he
    all_goals
      simp only [he, failed]
      erw [WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩

theorem Ready.required [src.Fresh] (h : Ready src s t lead ctx first) (kind : token.TokenKind)
    (go : full.Parser → Usize → Result (Step × full.Parser))
    (next : Nat → Initial.Reply Full.Node)
    (cont : ∀ (u : full.Parser) (stop : Usize) (tr : Initial.Derivation),
      full.Extends t u → Ready src s u (lead.moved stop) ctx (first.append tr) →
      go u stop ⦃ k out => Goal src s lead (first.append tr) (next stop.val) k out ⦄) :
    (do
      let (r, u) ← import_token.take src t lead.q.pos kind .Required
      match r with
      | .Ok span => go u span.stop
      | .Err e => do let k ← failed e; ok (k, u)) ⦃ k out =>
      Goal src s lead first (Initial.bindReply
        (Full.typeCloseRequired src.spec ctx lead.q.pos.val (specTokenKind kind))
        (fun _ q => next q)) k out ⦄ := by
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos kind .Required ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨h.ext.trans more, post⟩
    all_goals
      refine ⟨h.ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    simp only [Goal, hit, Full.import_bind_hit, Full.prependReply_append]
    exact cont u span.stop word more ready

end seedbed_typescript.parser.driver.control
