import Spec.TypeScript.Lexical.TemplateLiteralValid

namespace Spec.TypeScript

def Span.includes (i : Nat) (s : Span) : Bool := decide (s.start ≤ i ∧ i < s.stop)

theorem Covers.count_byte {n p q : Nat} {ss : List Span} (h : Covers n p q ss) (i : Nat) :
    ss.countP (Span.includes i) = if p ≤ i ∧ i < q then 1 else 0 := by
  induction ss generalizing p with
  | nil => simp [h.1]
  | cons s ss ih =>
    obtain ⟨hs, hl, ht⟩ := h
    have hh := ht.bounds.1
    simp only [List.countP_cons, ih ht, Span.includes, decide_eq_true_eq, hs]
    grind

def templateUnitSpans (pos : Nat) : List TemplateUnit → List Span
  | [] => []
  | u :: us => ⟨pos, u.next⟩ :: templateUnitSpans u.next us

def TemplateLiteral.body (t : TemplateLiteral) : Span :=
  ⟨t.span.start + 1, t.span.stop - t.delimiter.bytes.length⟩

def TemplateLiteral.spans (t : TemplateLiteral) : List Span :=
  ⟨t.span.start, t.body.start⟩ ::
    (templateUnitSpans t.body.start t.characters ++ [⟨t.body.stop, t.span.stop⟩])

variable {src : Source} {pos stop : Nat} {continuation tagged : Bool} {t : TemplateLiteral}

theorem TemplateSteps.covers {us : List TemplateUnit} (h : TemplateSteps src tagged pos stop us)
    (hb : stop ≤ src.length) : Covers src.length pos stop (templateUnitSpans pos us) := by
  induction h with
  | nil => exact ⟨rfl, hb⟩
  | cons hu _ ih => exact ⟨rfl, Nat.le_of_lt (templateStep_valid hu).1, ih hb⟩

theorem templateLiteral_boundary (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    templateStart src pos continuation = some t.body.start ∧
    TemplateSteps src (!continuation || tagged) t.body.start t.body.stop t.characters ∧
    matchBytes src t.body.stop t.delimiter.bytes = some t.span.stop := by
  obtain ⟨hp, _, hs, hr, _⟩ := templateLiteral_some.mp h
  obtain ⟨last, steps, hd⟩ := templateRun_ok.mp hr
  have he : t.body.stop = last := by
    simp only [TemplateLiteral.body, (matchBytes_bounds hd).1, Nat.add_sub_cancel]
  rw [he, show t.body.start = pos + 1 by simp [TemplateLiteral.body, hp]]
  exact ⟨hs, steps, hd⟩

theorem templateLiteral_spans (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    Covers src.length pos t.span.stop t.spans := by
  obtain ⟨hp, _, hh, _⟩ := templateLiteral_valid h
  obtain ⟨_, steps, _⟩ := templateLiteral_boundary h
  have hb : t.body.stop ≤ t.span.stop := Nat.sub_le _ _
  refine ⟨hp, hp ▸ Nat.le_succ _, ?_⟩
  exact (steps.covers (Nat.le_trans hb hh)).append ⟨rfl, hb, rfl, hh⟩

theorem templateLiteral_rebuild (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    t.spans.flatMap (·.bytes src) ++ src.drop t.span.stop = src.drop pos :=
  (templateLiteral_spans h).rebuild

theorem templateLiteral_bytes (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    t.spans.flatMap (·.bytes src) = t.span.bytes src := by
  apply List.append_cancel_right (bs := src.drop t.span.stop)
  rw [templateLiteral_rebuild h, Span.bytes, (templateLiteral_valid h).1]
  have hl := (templateLiteral_spans h).bounds.1
  have hd : (src.drop pos).drop (t.span.stop - pos) = src.drop t.span.stop := by
    rw [List.drop_drop, Nat.add_sub_of_le hl]
  rw [← hd, List.take_append_drop]

def TemplateLiteral.owns (t : TemplateLiteral) (before after : List Span) (i : Nat) : Prop :=
  t.span.includes i ∧ (before ++ t.span :: after).countP (Span.includes i) = 1 ∧
    t.spans.countP (Span.includes i) = 1

theorem templateLiteral_once (h : templateLiteral src pos continuation tagged = .ok (some t))
    {before after : List Span} {i : Nat} (hp : Covers src.length 0 pos before)
    (hs : Covers src.length t.span.stop src.length after) (lo : pos ≤ i) (hi : i < t.span.stop) :
    t.owns before after i := by
  obtain ⟨he, _, hh, _⟩ := templateLiteral_valid h
  have hc : Covers src.length pos src.length (t.span :: after) :=
    ⟨he, Nat.le_trans lo (Nat.le_of_lt hi), hs⟩
  unfold TemplateLiteral.owns
  rw [(hp.append hc).count_byte, (templateLiteral_spans h).count_byte]
  simp [Span.includes, he, lo, hi, Nat.lt_of_lt_of_le hi hh]

theorem templateLiteral_braces (h : templateLiteral src pos continuation tagged = .ok (some t))
    {before after : List Span} (hp : Covers src.length 0 pos before)
    (hs : Covers src.length t.span.stop src.length after) :
    (continuation = true → src[pos]? = some 125 ∧ t.owns before after pos) ∧
    (t.delimiter = .substitution →
      src[t.span.stop - 1]? = some 123 ∧ t.owns before after (t.span.stop - 1)) := by
  obtain ⟨_, hl, _⟩ := templateLiteral_valid h
  obtain ⟨ho, _, hc⟩ := templateLiteral_boundary h
  constructor
  · intro cont
    refine ⟨?_, templateLiteral_once h hp hs (Nat.le_refl _) (by grind)⟩
    simp [templateStart, cont, matchBytes, readByte] at ho
    grind
  · intro delim
    refine ⟨?_, templateLiteral_once h hp hs (by grind) (by grind)⟩
    simp [delim, TemplateDelimiter.bytes, matchBytes, readByte] at hc
    grind

end Spec.TypeScript
