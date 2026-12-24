import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJsxTag
import Spec.TypeScript.Full.ReadNamedEval
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.RunHitLe
import Spec.TypeScript.Full.JsxNameEval
import Spec.TypeScript.Full.JsxPairEval
import Spec.TypeScript.Full.JsxTagRun
import Spec.TypeScript.Full.JsxMemberRun
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

inductive JsxName : Node → Prop where
  | ident (ctx : Context) (s : Span) :
      JsxName (.inContext ctx s .identifier (.derived .nil))
  | self (ctx : Context) (s : Span) : JsxName (.inContext ctx s .thisKeyword .nil)
  | qualified (ctx : Context) (s l r : Span) :
      JsxName (.inContext ctx s .jsxNamespacedName
        (.child (.inContext ctx l .identifier (.derived .nil))
          (.child (.inContext ctx r .identifier (.derived .nil)) .nil)))
  | dot (ctx : Context) (s r : Span) {left : Node} (base : JsxName left) :
      JsxName (.inContext ctx s .propertyAccessExpression
        (.child left (.optional none (.child (.inContext ctx r .identifier (.derived .nil)) .nil))))

variable {src : Source} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {v : Node}
  {extra : Rule → Bool}

theorem Node.jsxSegments_self (src : Source) (s : Span) (f : Flags) :
    (Node.mk s .thisKeyword .nil f).jsxSegments src = [(.thisKeyword, s.bytes src)] := by
  rw [Node.jsxSegments, Node.preorder_eq]
  rfl

theorem JsxName.key_nonempty (h : JsxName v) (src : Source) : v.jsxKey src ≠ [] := by
  cases h <;> simp [Node.inContext, Node.jsxKey, Node.jsxSegments_identifier,
    Node.jsxSegments_namespace, Node.jsxSegments_self, Node.jsxSegments_member]

private theorem name_inj (xs : List Kind) (distinct : (xs.map Kind.name).Nodup)
    {k l : Kind} (hk : k ∈ xs) (hl : l ∈ xs) (same : k.name = l.name) : k = l := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨avoid, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp hk with rfl | hk' <;> rcases List.mem_cons.mp hl with rfl | hl'
    · rfl
    · exact False.elim (avoid (List.mem_map.mpr ⟨_, hl', same.symm⟩))
    · exact False.elim (avoid (List.mem_map.mpr ⟨_, hk', same⟩))
    · exact ih tail hk' hl'

private theorem segments_inj {α β} {f : α → β} (inj : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj eq
      rw [inj head, ih tail]

theorem jsxKey_iff {a b : Node} :
    a.jsxKey src = b.jsxKey src ↔ a.jsxSegments src = b.jsxSegments src := by
  have inj : Function.Injective (fun p : Kind × Source => (p.1.name, p.2)) := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h
    obtain ⟨names, bytes⟩ := Prod.mk.inj h
    exact Prod.ext (name_inj kinds kinds_distinct (kinds_complete k) (kinds_complete l) names) bytes
  exact (segments_inj inj).eq_iff

private theorem jsxBase_shape (ctx : Context) (t : Token) : JsxName (.jsxBase ctx t) := by
  unfold Node.jsxBase
  split
  · exact .self _ _
  · exact .ident _ _

private theorem jsxSuffix_shape {src : Read.Input} (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxMemberPart =
    .hit v stop tr) : ∃ s, v = Node.inContext ctx s .identifier (.derived .nil) := by
  obtain ⟨publicName, _, _, _, _, _, _, _, _, prop, _⟩ := Read.jsxMemberPart_hit hit
  cases d with
  | zero => cases prop
  | succ d =>
    rw [Read.run_property_access, Read.propertyAccessReply] at prop
    split at prop
    · contradiction
    split at prop
    · contradiction
    split at prop
    next =>
      unfold Read.propertyLook propertyHit at prop
      split at prop
      all_goals repeat first | split at prop | contradiction
      all_goals cases prop; first | exact False.elim (publicName rfl) | exact ⟨_, rfl⟩
    · contradiction

private theorem jsxMember_shape {src : Read.Input} (hit : Read.run grammar src d .jsx_member_name ctx pos =
    .hit v stop tr) : JsxName v := by
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxMemberName = .hit v stop tr at hit
    obtain ⟨_, _, m, _⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨base, first, rest⟩, seq, rfl⟩ := Doc.eval_mapWithContext_hit.mp m
    obtain ⟨_, _, _, _, seq, _⟩ := Doc.eval_seq_hit.mp seq
    obtain ⟨_, _, _, head, repeated, _⟩ := Doc.eval_seq_hit.mp seq
    obtain ⟨s, rfl⟩ := jsxSuffix_shape head
    have chain : ∀ {xs : List Node} {p q : Nat} {tr : Derivation} {v : Node},
        Repeated (fun j => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx j jsxMemberPart) p xs q tr →
        JsxName v → JsxName (xs.foldl (Node.jsxMember ctx) v) := by
      intro xs p q tr v rep
      induction rep generalizing v with
      | stop => exact id
      | next step _ _ ih =>
        intro h
        obtain ⟨span, rfl⟩ := jsxSuffix_shape step
        exact ih (.dot ctx _ span h)
    exact chain (xs := rest) (v := Node.jsxMember ctx (Node.jsxBase ctx base)
      (Node.inContext ctx s .identifier (.derived .nil))) (Doc.eval_many_hit.mp repeated).2
      (.dot ctx _ s (jsxBase_shape ctx base))

theorem jsxTag_shape {src : Read.Input} (hit : Read.run grammar src d .jsx_tag_name ctx pos = .hit v stop tr) : JsxName v := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Read.run_jsx_tag_name, Read.jsxTagNameReply] at hit
    split at hit
    next =>
      cases ns : Read.run grammar src d .jsx_namespaced_name ctx pos with
      | hit «name» last first =>
        simp only [ns, markReply, choiceReply] at hit
        cases hit
        cases d with
        | zero => cases ns
        | succ d =>
          change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxNamespacedName = .hit v stop first at ns
          obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := jsxNamespacedName_hit ns
          exact .qualified _ _ _ _
      | fail reason =>
        cases reason <;> simp only [ns, markReply, choiceReply] at hit <;> try contradiction
        cases member : Read.run grammar src d .jsx_member_name ctx pos with
        | hit =>
          simp only [member] at hit
          cases hit
          exact jsxMember_shape member
        | fail why =>
          cases why <;> simp only [member, jsxTagBaseReply] at hit <;>
            try contradiction
          split at hit
          · contradiction
          next t _ _ _ => cases hit; exact jsxBase_shape _ t
    · contradiction

theorem jsxOpen_shape {src : Read.Input} (hit : Read.run (incremental extra) src d .jsx_opening_element ctx pos =
    .hit v stop tr) :
    (v.kind = .jsxOpeningElement ∨ v.kind = .jsxSelfClosingElement) ∧ JsxName v.jsxName ∧
      v.span.start < v.span.stop := by
  rw [Read.incremental_full (fun _ => by rw [hit]; intro bad; cases bad)] at hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxOpeningElement = .hit v stop tr at hit
    obtain ⟨⟨⟨l, «name», types, attrs⟩, sc, right⟩, p, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
    obtain ⟨q, _, _, hh, he, _⟩ := Doc.eval_seq_hit.mp p
    obtain ⟨hs, hk, a, b, _, _, _, tag, args, props, _⟩ := jsxOpeningHead_hit hh
    have grow : l.span.start < l.span.stop := by
      simpa [hk] using (Read.scan_valid (src := src) hs).1.2.2
    have next : a ≤ b := by
      cases types with
      | none => exact Nat.le_of_eq args.1.symm
      | some => exact Read.run_hit_le args
    obtain ⟨_, gt, final⟩ := jsxOpeningEnd_hit (Doc.eval_cut_hit.mp he)
    have endProgress : q < right.span.stop := by
      cases sc with
      | false => exact (Read.scan_progress (src := src) final.1 (by rw [gt]; decide)).1
      | true =>
        obtain ⟨slash, scanSlash, kind, close, _⟩ := final
        exact Nat.lt_trans (Read.scan_progress (src := src) scanSlash (by rw [kind]; decide)).1
          (Read.scan_progress (src := src) close (by rw [gt]; decide)).1
    have length : l.span.start < right.span.stop :=
      Nat.lt_trans (Nat.lt_of_lt_of_le grow (Nat.le_trans (Read.run_hit_le tag)
        (Nat.le_trans next (Read.run_hit_le props)))) endProgress
    cases sc
    · exact ⟨Or.inl rfl, jsxTag_shape tag, length⟩
    · exact ⟨Or.inr rfl, jsxTag_shape tag, length⟩

theorem jsxClose_shape {src : Read.Input} (hit : Read.run (incremental extra) src d .jsx_closing_element ctx pos =
    .hit v stop tr) :
    v.kind = .jsxClosingElement ∧ JsxName v.jsxName ∧ v.span.start + 2 ≤ v.span.stop := by
  rw [Read.incremental_full (fun _ => by rw [hit]; intro bad; cases bad)] at hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxClosingElement = .hit v stop tr at hit
    obtain ⟨l, «name», r, q, inner, hs, hk, tag, close, gt, rfl, rfl⟩ := jsxClosingElement_hit hit
    have left := (Read.scan_progress (src := src) hs (by rw [hk]; decide)).1
    have right := (Read.scan_progress (src := src) close (by rw [gt]; decide)).1
    exact ⟨rfl, jsxTag_shape tag, Nat.lt_of_le_of_lt (Nat.le_trans left (Read.run_hit_le tag)) right⟩

end Spec.TypeScript.Full
