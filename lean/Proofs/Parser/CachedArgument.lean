import Proofs.Parser.Assign
import Proofs.Parser.StatementBatch
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem result_witness {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

structure Cached (s : Parser) (pos : Usize) (hit : Hit tree.NodeId) : Prop where
  star : parser.«at» s pos .Star = ok false
  next : ∃ i : Usize, (pos + 1#usize : Result Usize) = ok i ∧
    parser.«at» s i .ColonEqual = ok false ∧ parser.«at» s i .Equal = ok false
  memo : memo_get s pos .Expression = ok (.Matched hit.value hit.«end»)
  rpar : parser.«at» s hit.«end» .Rpar = ok true

theorem cached_descend (s : Parser) (pos b : Usize) (hb : 0 < b.val) :
    ∃ y : Usize, descend s pos b = ok (.Ok y) ∧ y.val + 1 = b.val := by
  obtain ⟨v, hv, ⟨y, rfl, hy⟩ | ⟨h, _⟩⟩ := result_witness (descend_full s pos b)
  · exact ⟨y, hv, hy⟩
  · scalar_tac

theorem at_rpar_other (s : Parser) (pos : Usize) (k : token.TokenKind)
    (h : parser.«at» s pos .Rpar = ok true) (hk : k ≠ .Rpar) :
    parser.«at» s pos k = ok false := by
  have ht := at_kind_spec s pos .Rpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
  rw [h, WP.spec_ok] at ht
  obtain ⟨hlt, he⟩ := ht.mp rfl
  have hf : parser.«at» s pos k ⦃ r => r = false ⦄ := by
    unfold parser.«at»
    simp only [show pos < s.tokens.len by scalar_tac, ↓reduceIte]
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, he, WP.spec_ok]
    cases k <;> simp [token.TokenKind.read_discriminant] at hk ⊢
  obtain ⟨_, hr, rfl⟩ := result_witness hf
  exact hr

private theorem probe_at (s : Parser) (pos : Usize) (k : token.TokenKind) :
    ∃ v, parser.«at» s pos k = ok v := by
  have ht : parser.«at» s pos k ⦃ _ => True ⦄ := by
    unfold parser.«at»
    dsimp only
    split
    · step*
      simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq]
    · simp
  obtain ⟨v, hv, _⟩ := result_witness ht
  exact ⟨v, hv⟩

theorem cached_probe (s : Parser) (pos b : Usize) :
    ∃ v, expression.cached_argument s pos b = ok v ∧ ∀ hit, v = some hit →
      32 < b.val ∧ parser.«at» s pos .Rpar = ok false ∧ Cached s pos hit := by
  unfold expression.cached_argument
  split
  · exact ⟨none, rfl, by simp⟩
  have hb : 32 < b.val := by scalar_tac
  obtain ⟨r, hr⟩ := probe_at s pos .Rpar
  obtain ⟨star, hs⟩ := probe_at s pos .Star
  obtain ⟨m, hm, _, hu⟩ := result_witness (memo_get_exact s pos .Expression)
  simp only [hr, hs, hm, bind_ok]
  cases r
  case true => exact ⟨none, rfl, by simp⟩
  cases star
  case true => exact ⟨none, rfl, by simp⟩
  cases m with
  | Unknown | NoMatch => exact ⟨none, rfl, by simp⟩
  | Matched node e =>
    have hp : pos.val < s.memo.val.length := by
      by_contra h
      cases hu (Nat.le_of_not_gt h)
    rw [memo_length] at hp
    obtain ⟨i, hi, _⟩ := result_witness (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    obtain ⟨close, hc⟩ := probe_at s e .Rpar
    obtain ⟨assign, ha⟩ := probe_at s i .ColonEqual
    obtain ⟨equal, heq⟩ := probe_at s i .Equal
    simp only [hc, hi, ha, heq, bind_ok]
    cases close
    · exact ⟨none, rfl, by simp⟩
    cases assign
    case true => exact ⟨none, rfl, by simp⟩
    cases equal
    · refine ⟨some ⟨node, e⟩, rfl, ?_⟩
      rintro hit he
      cases he
      exact ⟨hb, trivial, hs, ⟨i, hi, ha, heq⟩, hm, hc⟩
    · exact ⟨none, rfl, by simp⟩

theorem cached_item (src : Slice U8) (s : Parser) (pos b : Usize) (hit : Hit tree.NodeId)
    (h : Cached s pos hit) (hb : 0 < b.val) :
    argument.argument_item src s pos b = ok (.Ok (some hit), s) := by
  obtain ⟨y, hd, _⟩ := cached_descend s pos b hb
  obtain ⟨i, hi, hcolon, heq⟩ := h.next
  obtain ⟨isName, hn⟩ := probe_at s pos .Name
  have hk : argument.keyword_argument s pos b = ok false := by
    unfold argument.keyword_argument
    split
    · cases isName <;> simp [hn, hi, heq]
    · rfl
  have hs : argument.parse_starred_expression src s pos b = ok (.Ok none, s) := by
    unfold argument.parse_starred_expression
    simp [hd, h.star, no_match, core.result.Result.Insts.CoreOpsTry.branch]
  have ha : expression.parse_assignment_expression src s pos b = ok (.Ok none, s) := by
    unfold expression.parse_assignment_expression
    cases isName <;> simp [hd, hn, hi, hcolon, no_match, core.result.Result.Insts.CoreOpsTry.branch]
  have he : expression.parse_expression src s pos b = ok (.Ok (some hit), s) := by
    unfold expression.parse_expression memoized
    simp [hd, h.memo, memo_found, matched, core.result.Result.Insts.CoreOpsTry.branch]
  have hc := at_rpar_other s hit.«end» .ColonEqual h.rpar (by simp)
  have hq := at_rpar_other s hit.«end» .Equal h.rpar (by simp)
  unfold argument.argument_item argument.named_or_plain_expression
  simp [hk, hs, ha, he, hc, hq, core.result.Result.Insts.CoreOpsTry.branch]

theorem cached_args (src : Slice U8) (s : Parser) (pos b : Usize) (hit : Hit tree.NodeId)
    (hb : 32 < b.val) (hop : parser.«at» s pos .Rpar = ok false)
    (hcl : parser.«at» s hit.«end» .Rpar = ok true)
    (hitem : ∀ x : Usize, 0 < x.val → argument.argument_item src s pos x = ok (.Ok (some hit), s)) :
    expression.parse_arguments src s pos b =
      ok (.Ok (some ⟨(oneVec hit.value, alloc.vec.Vec.new tree.NodeId), hit.«end»⟩), s) := by
  obtain ⟨x, hx, hxb⟩ := cached_descend s pos b (by scalar_tac)
  obtain ⟨y, hy, hyx⟩ := cached_descend s pos x (by scalar_tac)
  have hcomma := at_rpar_other s hit.«end» .Comma hcl (by simp)
  have hsep : separated_item src s hit.«end» y .CommaArgument = ok (.Ok none, s) := by
    unfold separated_item
    simp [separator, hcomma, no_match]
  have hrest : ∀ items, repeat_separated src s y .CommaArgument ⟨items, hit.«end»⟩ =
      ok (.Ok ⟨items, hit.«end»⟩, s) := by
    intro items
    unfold repeat_separated repeat_separated_loop
    simp [hsep, core.result.Result.Insts.CoreOpsTry.branch]
  have hargs : argument.positional_arguments src s pos y =
      ok (.Ok (some ⟨(oneVec hit.value, alloc.vec.Vec.new tree.NodeId), hit.«end»⟩), s) := by
    unfold argument.positional_arguments
    simp [hitem y (by scalar_tac), core.result.Result.Insts.CoreOpsTry.branch, first_item,
      oneVec_eq, hrest, argument.trailing_keywords, hcomma, no_match, matched]
  unfold expression.parse_arguments
  simp [show b > 32#usize by scalar_tac, hop, hx, core.result.Result.Insts.CoreOpsTry.branch,
    argument.parse_args, hy, hargs, optional, hcomma, hcl, matched]

@[step]
theorem keyword_argument_spec (s : Parser) (pos x : Usize) :
    argument.keyword_argument s pos x ⦃ b => b = true → 32 < x.val ∧
      Spec.kindAt (specToks s.tokens) pos.val = some .Name ∧
      Spec.kindAt (specToks s.tokens) (pos.val + 1) = some .Equal ⦄ := by
  unfold argument.keyword_argument
  split
  · step with at_kind_spec s pos .Name kind_name as ⟨b, hb⟩
    split
    · obtain ⟨hlt, hk⟩ := hb.mp ‹b = true›
      step as ⟨i, hi⟩
      apply WP.spec_mono (at_kind_spec s i .Equal
        (fun k => by cases k <;> simp [token.TokenKind.read_discriminant]))
      intro v hv h
      obtain ⟨hlt', hk'⟩ := hv.mp h
      rw [← hi]
      exact ⟨by scalar_tac, kindAt_of_at s.tokens s pos.val .Name rfl hlt hk,
        kindAt_of_at s.tokens s i.val .Equal rfl hlt' hk'⟩
    · simp
  · simp

end seedbed_python.parser
