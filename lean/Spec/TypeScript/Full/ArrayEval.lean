import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Fold
import Spec.TypeScript.Full.Rules.Array
import Spec.TypeScript.Lexical.Trace
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

variable {r : Rule} {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {item : Body r Node} {items : Items Node}

theorem arrayItems_hit (hit : Doc.eval src.entry src.bytes call ctx pos (arrayItems item) = .hit items stop tr) :
    ∃ xs, items = collectArray pos xs stop ∧
      Repeated (fun p => Doc.eval src.entry src.bytes call ctx p (arrayEntry item)) pos xs stop tr := by
  obtain ⟨⟨start, xs, last⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hs, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, _, _, hm, he, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_here] at hs he
  cases hs
  cases he
  refine ⟨xs, rfl, ?_⟩
  simpa [Derivation.append] using (Doc.eval_many_hit.mp hm).2

theorem arrayItems_bounds (hit : Doc.eval src.entry src.bytes call ctx pos (arrayItems item) = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ pos + items.values.length ≤ stop := by
  obtain ⟨xs, rfl, steps⟩ := arrayItems_hit hit
  exact ⟨rfl, by simpa [collectArray] using steps.bounds⟩

theorem eval_arrayEntry_none_iff {n : Node} :
    Doc.eval src.entry src.bytes call ctx pos (arrayEntry item) = .hit (n, none) stop tr ↔
      Doc.eval src.entry src.bytes call ctx pos item = .hit n stop tr ∧ n.kind = .omittedExpression := by
  rw [arrayEntry, Doc.eval_suffix_none, Doc.eval_cut]
  cases Doc.eval src.entry src.bytes call ctx stop (arraySeparator (r := r)) with
  | hit => simp [cutReply]
  | fail reason => cases reason <;> simp [cutReply]

theorem elision_comma {label : Alternative r} {t : Token} (ha : enabled r label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = .comma) :
    Doc.eval src.entry src.bytes call ctx pos (arrayEntry (elision label)) =
      .hit (Node.inContext ctx ⟨pos, pos⟩ .omittedExpression .nil, none) t.span.stop
        ⟨[t], [⟨r, label.val, pos, t.span.stop⟩]⟩ := by
  refine (eval_arrayEntry_none_iff (src := src)).mpr ⟨?_, rfl⟩
  rw [elision, Doc.eval_tag, ite_eq_left ha, Doc.eval_mapWithContext]
  simp [Doc.eval, tok, hs, hk, markReply, Derivation.append]

private theorem separator_bound {flag : Bool}
    (hit : Doc.eval src.entry src.bytes call ctx pos (arraySeparator (r := r)) = .hit flag stop tr) : pos ≤ stop := by
  simp only [arraySeparator, Doc.eval, tok] at hit
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [hs] at hit
  | ok t =>
    have bound := (Read.scan_valid (src := src) hs).1.1.bounds.1
    by_cases hc : t.kind = .comma
    · simp [hs, hc] at hit
      exact hit.2.1 ▸ bound
    by_cases hr : t.kind = .rightBracket <;> simp [hs, hc, hr, Failure.speculate] at hit
    exact Nat.le_of_eq hit.2.1

theorem arrayItems_order (hit : Doc.eval src.entry src.bytes call ctx pos (arrayItems item) = .hit items stop tr)
    (child : ∀ p n q t, Doc.eval src.entry src.bytes call ctx p item = .hit n q t →
      p ≤ n.span.start ∧ n.span.start ≤ n.span.stop ∧ n.span.stop ≤ q) :
    (∀ n ∈ items.values, pos ≤ n.span.start ∧ n.span.start ≤ n.span.stop ∧ n.span.stop ≤ stop) ∧
      items.values.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
  obtain ⟨xs, rfl, steps⟩ := arrayItems_hit hit
  clear hit
  simp only [collectArray]
  induction steps with
  | stop => simp
  | @next p pair q first xs last rest step lt tail ih =>
    obtain ⟨n, flag⟩ := pair
    have hb : p ≤ n.span.start ∧ n.span.start ≤ n.span.stop ∧ n.span.stop ≤ q := by
      cases flag with
      | none => exact child _ _ _ _ ((eval_arrayEntry_none_iff (src := src)).mp step).1
      | some b =>
        obtain ⟨_, _, _, hi, _, hs, _⟩ := Doc.eval_suffix_some.mp step
        obtain ⟨ha, hm, he⟩ := child _ _ _ _ hi
        exact ⟨ha, hm, Nat.le_trans he (separator_bound (Doc.eval_cut_hit.mp hs))⟩
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_cons]
    have hq := Nat.le_trans (Nat.le_add_right q _) tail.bounds
    refine ⟨⟨⟨hb.1, hb.2.1, Nat.le_trans hb.2.2 hq⟩, ?_⟩, ?_, ih.2⟩
    · intro a ha
      exact ⟨Nat.le_trans (Nat.le_of_lt lt) (ih.1 a ha).1, (ih.1 a ha).2⟩
    · exact fun a ha => Nat.le_trans hb.2.2 (ih.1 a ha).1

end Spec.TypeScript.Full
