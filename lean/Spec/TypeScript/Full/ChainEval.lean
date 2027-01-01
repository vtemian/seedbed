import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ChainContinuationEval
import Spec.TypeScript.Full.ChainMemberEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {c : Chain Node}

theorem chainStart_hit {call : Call Value} {question : Node} {s : Suffix}
    (hit : Doc.eval src.entry src.bytes call ctx pos chainStart = .hit (question, s) stop tr) :
    ∃ t inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .questionDot ∧
      question = Node.inContext ctx t.span .questionDotToken .nil ∧ s.stop = stop ∧
      call .optional_suffix ctx t.span.stop = .hit s.access stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.optional_chain, "start", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, first⟩, h, he⟩ := Doc.eval_mapWithContext_hit.mp h
  cases he
  obtain ⟨_, _, inner, ht, hs, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨scanned, hk, rfl, rfl⟩ := Read.normalToken_hit (src := src) ht
  obtain ⟨hl, hm⟩ := takenSuffix_hit (src := src) hs
  exact ⟨t, inner, scanned, hk, rfl, hl, Doc.eval_cut_hit.mp hm, rfl⟩

theorem optionalChain_hit
    (hit : Read.run grammar src (d + 1) .optional_chain ctx pos = .hit c stop tr) :
    ∃ t inner xs rest, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .questionDot ∧
      c.questionDot = Node.inContext ctx t.span .questionDotToken .nil ∧
      Read.run grammar src d .optional_suffix ctx t.span.stop = .hit c.first.access c.first.stop inner ∧
      Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p
        (chainContinuation src.language.typed))
        c.first.stop xs stop rest ∧ c.rest = xs.flatten ∧
      tr = Derivation.append ⟨t :: inner.tokens,
        ⟨.optional_chain, "start", pos, c.first.stop⟩ :: inner.marks⟩ rest := by
  rw [Read.run_step (g := grammar) (JavaScript.grammar_optional_chain src.language) (by decide), Read.eval] at hit
  obtain ⟨⟨⟨question, first⟩, xs⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, rest, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨t, inner, hs, hk, he, rfl, hf, rfl⟩ := chainStart_hit (src := src) hh
  exact ⟨t, inner, xs, rest, hs, hk, he, hf, (Doc.eval_many_hit.mp ht).2, rfl, rfl⟩

private theorem chainStep_order {xs : List Suffix} (hp : pos ≤ src.bytes.length)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (chainContinuation src.language.typed) = .hit xs stop tr) :
    ∃ bangs m, xs = bangs ++ [m] ∧ m.stop = stop ∧
      (∀ a ∈ bangs, pos < a.stop ∧ a.stop < stop) ∧ bangs.Pairwise (fun a b => a.stop < b.stop) := by
  rcases chainContinuation_hit (src := src) hit with ⟨s, h, rfl⟩ | ⟨bangs, q, _, m, _, hs, hm, rfl, rfl⟩
  · exact ⟨[], s, rfl, (takenSuffix_hit (src := src) h).1, by simp, by simp⟩
  have bound : q ≤ src.bytes.length := by
    clear hit hm
    induction hs with
    | stop => exact hp
    | next step _ _ ih =>
      obtain ⟨t, h, hk, _, _, rfl, _⟩ := (nonNullSuffix_hit (src := src) _ (by rfl)).mp (takenSuffix_hit (src := src) step).2
      exact ih (Read.scan_progress (src := src) h (by simp [hk])).2
  obtain ⟨he, h⟩ := takenSuffix_hit (src := src) hm
  have hl := (chainMember_progress (src := src) bound h).1
  obtain ⟨hb, ho⟩ := accessSuffixes_order (src := src) hs
  exact ⟨bangs, m, rfl, he, fun a ha =>
    ⟨(hb a ha).1, Nat.lt_of_le_of_lt (hb a ha).2 hl⟩, ho⟩

private theorem chainRest_order {xs : List (List Suffix)}
    (steps : Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p
      (chainContinuation src.language.typed)) pos xs stop tr)
    (bound : stop ≤ src.bytes.length) (s : Suffix) (hs : s.stop = pos) :
    (s :: xs.flatten).Pairwise (fun a b => a.stop < b.stop) ∧
      ((s :: xs.flatten).getLast (by simp)).stop = stop := by
  induction steps generalizing s with
  | stop => simpa
  | @next p x q first rest last trace hit lt tail ih =>
    have hq := Nat.le_trans (Nat.le_of_add_right_le tail.bounds) bound
    obtain ⟨bangs, m, rfl, hm, hb, ho⟩ :=
      chainStep_order (src := src) (Nat.le_trans (Nat.le_of_lt lt) hq) hit
    obtain ⟨ht, he⟩ := ih bound m hm
    rw [List.flatten_cons, ← List.append_cons]
    have hfirst : (s :: bangs).Pairwise (fun a b => a.stop < b.stop) :=
      List.pairwise_cons.mpr ⟨fun a ha => hs ▸ (hb a ha).1, ho⟩
    constructor
    · rw [← List.cons_append, List.pairwise_append]
      refine ⟨hfirst, ht, ?_⟩
      intro a ha b hmem
      have ha' : a.stop < q := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hs ▸ lt
        · exact (hb a ha).2
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hm ▸ ha'
      exact Nat.lt_trans ha' (hm ▸ (List.pairwise_cons.mp ht).1 b hmem)
    · exact (congrArg (fun x : Suffix => x.stop)
        (List.getLast_append_of_ne_nil (l := s :: bangs) (l' := m :: rest.flatten)
          (by simp) (by simp))).trans he

theorem optionalChain_order
    (hit : Read.run grammar src (d + 1) .optional_chain ctx pos = .hit c stop tr) :
    pos < c.first.stop ∧ (c.first :: c.rest).Pairwise (fun a b => a.stop < b.stop) ∧
      ((c.first :: c.rest).getLast (by simp)).stop = stop := by
  obtain ⟨t, inner, xs, rest, scanned, hk, _, first, steps, he, _⟩ := optionalChain_hit hit
  obtain ⟨lt, hb⟩ := Read.scan_progress (src := src) scanned (by simp [hk])
  have start := Nat.lt_trans lt (Read.run_progress grammar_checked rfl hb first).1
  have bound := (Read.run_progress grammar_checked rfl (Nat.le_trans (Nat.le_of_lt lt) hb) hit).2
  rw [he]
  exact ⟨start, chainRest_order (src := src) steps bound c.first rfl⟩

end Spec.TypeScript.Full
