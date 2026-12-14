import Proofs.Parser.ImportTotal
import Proofs.Parser.Assign
import Proofs.Parser.Factor
import Proofs.Parser.AtomActions
import Proofs.Parser.Cond
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def AliasPost (toks : alloc.vec.Vec token.Token) (s : Parser) (nm : text.TextRange) (pos after : Usize)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
    ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨
    (∃ id, r = .Ok (some ⟨id, after⟩) ∧ id.val = s.arena.nodes.val.length ∧
      ∃ (h1 : pos.val < toks.val.length) (h2 : after.val - 1 < toks.val.length),
        viewOf s' = (viewOf s).push ⟨.Alias ⟨nm, none⟩,
          ⟨(toks.val[pos.val]).range.start, (toks.val[after.val - 1]).range.«end»⟩⟩ ∧
        ¬ (Spec.kindAt (specToks toks) after.val = some .KwAs ∧
          Spec.kindAt (specToks toks) (after.val + 1) = some .Name)) ∨
    (∃ id e, r = .Ok (some ⟨id, e⟩) ∧ e.val = after.val + 2 ∧ id.val = s.arena.nodes.val.length ∧
      Spec.kindAt (specToks toks) after.val = some .KwAs ∧
      Spec.kindAt (specToks toks) (after.val + 1) = some .Name ∧
      ∃ (h3 : after.val + 1 < toks.val.length) (h1 : pos.val < toks.val.length) (h2 : e.val - 1 < toks.val.length),
        viewOf s' = (viewOf s).push ⟨.Alias ⟨nm, some ⟨(toks.val[after.val + 1]'h3).range.start,
          (toks.val[after.val + 1]'h3).range.«end»⟩⟩,
          ⟨(toks.val[pos.val]).range.start, (toks.val[e.val - 1]).range.«end»⟩⟩))

theorem alias_after_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (nm : text.TextRange)
    (pos after : Usize) (hg : Good toks s) (hr : Room toks) (hlt : pos.val < after.val)
    (hle : after.val ≤ toks.val.length) :
    import.alias_after s nm pos after ⦃ r s' => AliasPost toks s nm pos after r s' ⦄ := by
  have ht := hg.1
  unfold import.alias_after
  step with at_kind_spec s after .KwAs (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  split
  · rename_i hb1
    obtain ⟨hl1, hk1⟩ := hb.mp hb1
    have hk1' := kindAt_of_at toks s after.val .KwAs ht hl1 hk1
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
    split
    · rename_i hb3
      obtain ⟨hl2, hk2⟩ := hb2.mp hb3
      have hk2' := kindAt_of_at toks s i.val .Name ht hl2 hk2
      step as ⟨i1, hi1⟩
      have hl2' : i.val < toks.val.length := by rw [← ht]; exact hl2
      step with node_range_exact s i i1 hl2 (by scalar_tac) as ⟨tr, htr⟩
      step with finish_range toks s (.Alias ⟨nm, some tr⟩) pos i1 hg hr (by scalar_tac) (by scalar_tac)
        as ⟨r3, s3, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
      · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
      · refine ⟨f1, f2, f3, Or.inr (Or.inr ⟨id, i1, rfl, by scalar_tac, hid, hk1', ?_, ?_, hpl, hel, ?_⟩)⟩
        · rw [hi] at hk2'
          exact hk2'
        · rw [← ht]; scalar_tac
        · rw [hn, htr]
          have : i.val = after.val + 1 := by scalar_tac
          simp only [ht, this]
    · rename_i hb3
      step with finish_range toks s (.Alias ⟨nm, none⟩) pos after hg hr hlt hle as ⟨r3, s3, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
      · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
      · refine ⟨f1, f2, f3, Or.inr (Or.inl ⟨id, rfl, hid, hpl, hel, hn, ?_⟩)⟩
        rintro ⟨-, h2⟩
        exact kindAt_of_not_at toks s i.val .Name ht (fun h => hb3 (hb2.mpr h)) (by rw [hi] at *; exact h2)
  · rename_i hb1
    step with finish_range toks s (.Alias ⟨nm, none⟩) pos after hg hr hlt hle as ⟨r3, s3, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
    · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
    · refine ⟨f1, f2, f3, Or.inr (Or.inl ⟨id, rfl, hid, hpl, hel, hn, ?_⟩)⟩
      rintro ⟨h1, -⟩
      exact kindAt_of_not_at toks s after.val .KwAs ht (fun h => hb1 (hb.mpr h)) h1

end seedbed_python.parser
