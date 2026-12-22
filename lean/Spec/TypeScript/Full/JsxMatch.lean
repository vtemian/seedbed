import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

def Node.jsxSegment (src : Source) (n : Node) : Kind × Source :=
  (n.kind, match n.kind with
    | .identifier | .thisKeyword => n.span.bytes src
    | _ => [])

def Node.jsxSegments (src : Source) (n : Node) : List (Kind × Source) :=
  n.preorder.map (Node.jsxSegment src)

def jsxNamesMatch (src : Source) (a b : Node) : Bool :=
  decide (a.jsxSegments src = b.jsxSegments src)

theorem jsxNamesMatch_iff {src : Source} {a b : Node} :
    jsxNamesMatch src a b = true ↔ a.jsxSegments src = b.jsxSegments src := by
  simp [jsxNamesMatch]

theorem jsxNamesMatch_refl (src : Source) (a : Node) : jsxNamesMatch src a a = true :=
  jsxNamesMatch_iff.mpr rfl

theorem jsxNamesMatch_kind {src : Source} {a b : Node} (h : jsxNamesMatch src a b = true) :
    a.kind = b.kind := by
  have eq := jsxNamesMatch_iff.mp h
  unfold Node.jsxSegments at eq
  rw [Node.preorder_eq a, Node.preorder_eq b, List.map_cons, List.map_cons] at eq
  exact congrArg Prod.fst (List.cons.inj eq).1

theorem Node.jsxSegments_identifier (src : Source) (s : Span) (f : Flags) :
    (Node.mk s .identifier (.derived .nil) f).jsxSegments src = [(.identifier, s.bytes src)] := by
  rw [Node.jsxSegments, Node.preorder_eq]
  rfl

theorem jsxNamesMatch_identifier (src : Source) (s t : Span) (f g : Flags) :
    jsxNamesMatch src (.mk s .identifier (.derived .nil) f)
      (.mk t .identifier (.derived .nil) g) = true ↔ s.bytes src = t.bytes src := by
  simp [jsxNamesMatch_iff, Node.jsxSegments_identifier]

theorem Node.jsxSegments_namespace (src : Source) (s : Span) (f : Flags) (a b : Node) :
    (Node.mk s .jsxNamespacedName (.child a (.child b .nil)) f).jsxSegments src =
      (.jsxNamespacedName, []) :: (a.jsxSegments src ++ b.jsxSegments src) := by
  unfold Node.jsxSegments
  rw [Node.preorder_eq, List.map_cons]
  change (Kind.jsxNamespacedName, []) ::
    ((a.preorder ++ (b.preorder ++ [])).map (Node.jsxSegment src)) = _
  rw [List.append_nil, List.map_append]

theorem Node.jsxSegments_member (src : Source) (s : Span) (f : Flags) (a b : Node) :
    (Node.mk s .propertyAccessExpression (.child a (.optional none (.child b .nil))) f).jsxSegments src =
      (.propertyAccessExpression, []) :: (a.jsxSegments src ++ b.jsxSegments src) := by
  unfold Node.jsxSegments
  rw [Node.preorder_eq, List.map_cons]
  change (Kind.propertyAccessExpression, []) ::
    ((a.preorder ++ (b.preorder ++ [])).map (Node.jsxSegment src)) = _
  rw [List.append_nil, List.map_append]

theorem jsxNamesMatch_namespace (src : Source) (s t : Span) (f g : Flags) (a b x y : Span) :
    jsxNamesMatch src
      (.mk s .jsxNamespacedName (.child (.mk a .identifier (.derived .nil) f)
        (.child (.mk b .identifier (.derived .nil) f) .nil)) f)
      (.mk t .jsxNamespacedName (.child (.mk x .identifier (.derived .nil) g)
        (.child (.mk y .identifier (.derived .nil) g) .nil)) g) = true ↔
      a.bytes src = x.bytes src ∧ b.bytes src = y.bytes src := by
  simp [jsxNamesMatch_iff, Node.jsxSegments_namespace, Node.jsxSegments_identifier]

private theorem snoc_eq {α : Type} (a b : List α) (x y : α) :
    a ++ [x] = b ++ [y] ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have hr : x = y ∧ a.reverse = b.reverse := by simpa using congrArg List.reverse h
    exact ⟨by simpa using congrArg List.reverse hr.2, hr.1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem jsxNamesMatch_member (src : Source) (s t : Span) (f g : Flags) (a b : Node) (x y : Span) :
    jsxNamesMatch src
      (.mk s .propertyAccessExpression (.child a (.optional none
        (.child (.mk x .identifier (.derived .nil) f) .nil))) f)
      (.mk t .propertyAccessExpression (.child b (.optional none
        (.child (.mk y .identifier (.derived .nil) g) .nil))) g) = true ↔
      jsxNamesMatch src a b = true ∧ x.bytes src = y.bytes src := by
  simp [jsxNamesMatch_iff, Node.jsxSegments_member, Node.jsxSegments_identifier, snoc_eq]

private def uiMember (p q : Nat) : Node :=
  .mk ⟨p, q + 1⟩ .propertyAccessExpression
    (.child (.mk ⟨p, p + 2⟩ .identifier (.derived .nil) {})
      (.optional none (.child (.mk ⟨q, q + 1⟩ .identifier (.derived .nil) {}) .nil))) {}

example : jsxNamesMatch ("UI.A UI . A".toList.map Char.toNat) (uiMember 0 3) (uiMember 5 10) = true := by
  unfold uiMember
  rw [jsxNamesMatch_member, jsxNamesMatch_identifier]
  decide +kernel

example : jsxNamesMatch ("UI.A UI.a".toList.map Char.toNat) (uiMember 0 3) (uiMember 5 8) = false := by
  apply Bool.eq_false_iff.mpr
  unfold uiMember
  rw [jsxNamesMatch_member, jsxNamesMatch_identifier]
  decide +kernel

end Spec.TypeScript.Full
