import Proofs.Parser.Basic
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem concrete {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem track_stmt (old : Bool) (k : tree.Stmt) :
    action.track_pattern old (.Stmt k) = ok old := by
  simp [action.track_pattern]

theorem finish_eq (s : Parser) (pos q : Usize) (k : tree.Stmt)
    (h : pos.val < s.tokens.val.length) (hq : q.val = pos.val + 1) :
    statement.finish_keyword s ⟨.Stmt k, s.tokens.val[pos.val].range⟩ q =
      action.finish s (.Stmt k) pos q := by
  have hr : action.node_range s pos q ⦃ r => r = s.tokens.val[pos.val].range ⦄ := by
    unfold action.node_range start_offset end_offset
    dsimp only
    simp only [show pos < s.tokens.len by scalar_tac, show pos < q by scalar_tac,
      show q ≤ s.tokens.len by scalar_tac, ↓reduceIte]
    step as ⟨first, hfirst⟩
    step as ⟨prev, hprev, _⟩
    step as ⟨last, hlast⟩
    have eq : prev = pos := UScalar.eq_of_val_eq (by scalar_tac)
    subst prev
    subst first
    subst last
    rfl
  obtain ⟨_, he, rfl⟩ := concrete hr
  unfold action.finish action.add_node statement.finish_keyword
  simp only [he, track_stmt, bind_ok, Std.bind_assoc]
  congr 1
  funext pair
  rcases pair with ⟨r,t⟩
  conv_rhs =>
    arg 1
    change ok (r, ({ s with arena := t } : Parser))
  rw [bind_ok]
  simp only [matched, bind_ok]
  rfl

def keywordRule (kind : token.TokenKind) (stmt : tree.Stmt) (_src : Slice U8)
    (s : Parser) (pos b : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let r ← descend s pos b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let found ← parser.«at» s pos kind
    if found then
      let q ← pos + 1#usize
      action.finish s (.Stmt stmt) pos q
    else
      let miss ← no_match tree.NodeId
      ok (miss, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (err, s)

theorem runtime_pass : statement.parse_pass_stmt = keywordRule .KwPass .Pass := by
  funext src s pos b
  obtain ⟨r, hr, _⟩ := concrete (descend_spec s pos b)
  unfold statement.parse_pass_stmt keywordRule
  cases r with
  | Err e => simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | Ok next =>
    simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parser.«at»]
    by_cases h : pos.val < s.tokens.val.length
    · have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token)
          s.tokens pos ⦃ r => r = s.tokens.val[pos.val] ⦄ := by step*
      obtain ⟨_, he, rfl⟩ := concrete hget
      obtain ⟨q, hq, hv⟩ := concrete (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      simp only [show ¬ pos ≥ s.tokens.len by scalar_tac, show pos < s.tokens.len by scalar_tac,
        ↓reduceIte, he, no_match, bind_ok, hq, finish_eq s pos q _ h hv]
      congr 1
      cases (s.tokens.val[pos.val]).kind <;>
        simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, token.TokenKind.read_discriminant]
    · simp only [show pos ≥ s.tokens.len by scalar_tac, show ¬ pos < s.tokens.len by scalar_tac,
        ↓reduceIte, no_match, bind_ok]
      rfl

theorem runtime_break : statement.parse_break_stmt = keywordRule .KwBreak .Break := by
  funext src s pos b
  obtain ⟨r, hr, _⟩ := concrete (descend_spec s pos b)
  unfold statement.parse_break_stmt keywordRule
  cases r with
  | Err e => simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | Ok next =>
    simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parser.«at»]
    by_cases h : pos.val < s.tokens.val.length
    · have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token)
          s.tokens pos ⦃ r => r = s.tokens.val[pos.val] ⦄ := by step*
      obtain ⟨_, he, rfl⟩ := concrete hget
      obtain ⟨q, hq, hv⟩ := concrete (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      simp only [show ¬ pos ≥ s.tokens.len by scalar_tac, show pos < s.tokens.len by scalar_tac,
        ↓reduceIte, he, no_match, bind_ok, hq, finish_eq s pos q _ h hv]
      congr 1
      cases (s.tokens.val[pos.val]).kind <;>
        simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, token.TokenKind.read_discriminant]
    · simp only [show pos ≥ s.tokens.len by scalar_tac, show ¬ pos < s.tokens.len by scalar_tac,
        ↓reduceIte, no_match, bind_ok]
      rfl

theorem runtime_continue : statement.parse_continue_stmt = keywordRule .KwContinue .Continue := by
  funext src s pos b
  obtain ⟨r, hr, _⟩ := concrete (descend_spec s pos b)
  unfold statement.parse_continue_stmt keywordRule
  cases r with
  | Err e => simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | Ok next =>
    simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parser.«at»]
    by_cases h : pos.val < s.tokens.val.length
    · have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token)
          s.tokens pos ⦃ r => r = s.tokens.val[pos.val] ⦄ := by step*
      obtain ⟨_, he, rfl⟩ := concrete hget
      obtain ⟨q, hq, hv⟩ := concrete (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      simp only [show ¬ pos ≥ s.tokens.len by scalar_tac, show pos < s.tokens.len by scalar_tac,
        ↓reduceIte, he, no_match, bind_ok, hq, finish_eq s pos q _ h hv]
      congr 1
      cases (s.tokens.val[pos.val]).kind <;>
        simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, token.TokenKind.read_discriminant]
    · simp only [show pos ≥ s.tokens.len by scalar_tac, show ¬ pos < s.tokens.len by scalar_tac,
        ↓reduceIte, no_match, bind_ok]
      rfl

end seedbed_python.parser
