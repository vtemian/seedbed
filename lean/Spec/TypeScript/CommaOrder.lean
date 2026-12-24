import Spec.TypeScript.Lexical.Trace
import Spec.TypeScript.Separated

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {item : Form Out r α} {allowEmpty allowTrailing : Bool}

private theorem comma_progress {t : Token}
    (hit : eval src call ctx pos (tok (r := r) .comma) = .hit t stop tr) : pos < stop := by
  rw [tok, eval] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk => cases hit; exact (scan_progress hs hk.2).1
    · contradiction

private theorem trailing_bound {last : Option Token}
    (hit : eval src call ctx pos (.trailing (tok (r := r) .comma) allowTrailing) = .hit last stop tr) :
    pos ≤ stop := by
  cases last with
  | none => exact Nat.le_of_eq (eval_trailing_hit.mp hit).2.1.symm
  | some => exact Nat.le_of_lt (comma_progress (eval_trailing_hit.mp hit).2)

private theorem commaRest_order (span : α → Span) {xs : List (Token × α)}
    (steps : Repeated (fun p => eval src call ctx p (tok .comma ⋄ item)) pos xs stop tr)
    (child : ∀ p x q t, eval src call ctx p item = .hit x q t →
      p ≤ (span x).start ∧ (span x).start ≤ (span x).stop ∧ (span x).stop ≤ q) :
    (∀ x ∈ xs.map Prod.snd, pos < (span x).start ∧ (span x).start ≤ (span x).stop ∧ (span x).stop ≤ stop) ∧
      (xs.map Prod.snd).Pairwise (fun a b => (span a).stop < (span b).start) := by
  induction steps with
  | stop => simp
  | @next p pair q first xs last rest step lt tail ih =>
    obtain ⟨comma, x⟩ := pair
    obtain ⟨_, _, _, hc, hx, _⟩ := eval_seq_hit.mp step
    obtain ⟨ha, hm, he⟩ := child _ _ _ _ hx
    have hq := Nat.le_trans (Nat.le_add_right q _) tail.bounds
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_cons]
    refine ⟨⟨⟨Nat.lt_of_lt_of_le (comma_progress hc) ha, hm, Nat.le_trans he hq⟩, ?_⟩, ?_, ih.2⟩
    · exact fun a h => ⟨Nat.lt_trans lt (ih.1 a h).1, (ih.1 a h).2⟩
    · exact fun a h => Nat.lt_of_le_of_lt he (ih.1 a h).1

theorem commaItems_order (span : α → Span) {items : Items α}
    (hit : eval src call ctx pos (.commaItems item allowEmpty allowTrailing) = .hit items stop tr)
    (child : ∀ p x q t, eval src call ctx p item = .hit x q t →
      p ≤ (span x).start ∧ (span x).start ≤ (span x).stop ∧ (span x).stop ≤ q) :
    (∀ x ∈ items.values, pos ≤ (span x).start ∧ (span x).start ≤ (span x).stop ∧ (span x).stop ≤ stop) ∧
      items.values.Pairwise (fun a b => (span a).stop < (span b).start) := by
  rw [eval_commaItems] at hit
  generalize he : eval src call ctx pos (.separated1 item (tok .comma) allowTrailing) = result at hit
  cases result with
  | fail reason => cases reason <;> cases allowEmpty <;> cases hit <;> simp
  | hit s last trace =>
    cases hit
    obtain ⟨q, _, _, _, _, hx, _, steps, ht, _⟩ := eval_separated1_hit.mp he
    obtain ⟨ha, hm, hend⟩ := child _ _ _ _ hx
    obtain ⟨bounds, order⟩ := commaRest_order span steps child
    have hb := trailing_bound ht
    have hq := Nat.le_trans (Nat.le_add_right q _) steps.bounds
    simp only [Separated.values, List.pairwise_cons, List.forall_mem_cons]
    refine ⟨⟨⟨ha, hm, Nat.le_trans hend (Nat.le_trans hq hb)⟩, ?_⟩, ?_, order⟩
    · intro a h
      obtain ⟨hl, hw, hr⟩ := bounds a h
      have hp := Nat.le_trans ha (Nat.le_trans hm hend)
      exact ⟨Nat.le_trans hp (Nat.le_of_lt hl), hw, Nat.le_trans hr hb⟩
    · exact fun a h => Nat.lt_of_le_of_lt hend (bounds a h).1

end Spec.TypeScript.Initial
