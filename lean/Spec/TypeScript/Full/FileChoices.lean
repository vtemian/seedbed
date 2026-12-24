import Spec.TypeScript.Full.FileSignal

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

structure Choice (α : Type) where
  direct : Option α
  «meta» : Option α
  possible : Bool
  candidates : List Bool

def Choice.empty {α : Type} : Choice α := ⟨none, none, false, []⟩

def Choice.append {α : Type} (a b : Choice α) : Choice α :=
  ⟨a.direct <|> b.direct, a.meta <|> b.meta, a.possible || b.possible,
    a.candidates ++ b.candidates⟩

def Choice.indicator {α : Type} (x : Choice α) := x.direct <|> x.meta

theorem Choice.append_assoc {α : Type} (a b c : Choice α) :
    (a.append b).append c = a.append (b.append c) := by
  obtain ⟨d, m, p, cs⟩ := a
  cases d <;> cases m <;> cases p <;> simp [append]

theorem Choice.empty_append {α : Type} (a : Choice α) : empty.append a = a := rfl

theorem Choice.append_empty {α : Type} (a : Choice α) : a.append empty = a := by
  obtain ⟨d, m, p, cs⟩ := a
  cases d <;> cases m <;> cases p <;> simp [append, empty]

def mark {α : Type} (root : α) (r : Row α) (retry : Bool) : Choice α :=
  ⟨if r.explicit then some root else none, r.tree.meta, retry || r.child.possible,
    [retry || (r.tree.possible && !r.active)]⟩

variable {src : Source} {kind : Spec.TypeScript.FileKind}

def selectFirst (xs : List (FirstElement src kind)) : Choice (Option Node) :=
  let ns := xs.map fun x => x.item.node
  ⟨(ns.find? Node.explicitModule).map some,
    ((ns.flatMap Node.preorder).find? (Node.isImportMeta src)).map some,
    xs.any FirstElement.possible, xs.map fun e => e.mark.candidate⟩

private theorem or_map {α β : Type} (x y : Option α) (f : α → β) :
    (x.or y).map f = (x.map f <|> y.map f) := by cases x <;> rfl

theorem selectFirst_append (xs ys : List (FirstElement src kind)) :
    selectFirst (xs ++ ys) = (selectFirst xs).append (selectFirst ys) := by
  simp only [selectFirst, Choice.append, List.map_append, List.find?_append,
    List.flatMap_append, or_map, List.any_append]

theorem selectFirst_one (e : FirstElement src kind) :
    selectFirst [e] =
      mark (some e.item.node) (inspect src e.item.node) e.diagnostic.isSome := by
  simp only [selectFirst, mark, List.map_singleton, List.find?_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.any_cons, List.any_nil, Bool.or_false,
    FirstElement.possible, FirstElement.mark, inspect, Row.child, «meta»]
  by_cases he : e.item.node.explicitModule = true
  · simp only [he]
    cases e.diagnostic <;> rfl
  · simp only [Bool.eq_false_iff.mpr he]
    cases e.diagnostic <;> rfl

theorem selectFirst_indicator (xs : List (FirstElement src kind)) :
    (selectFirst xs).indicator =
      (fileModuleIndicator src (xs.map fun e => e.item.node)).map some := by
  simp only [selectFirst, Choice.indicator, fileModuleIndicator, moduleIndicator]
  cases (xs.map fun e => e.item.node).find? Node.explicitModule <;> rfl

def selectedIndicator (src : Source) (prior : Option (Option Node))
    (xs : List Node) : Option (Option Node) :=
  (xs.find? Node.explicitModule).map some <|>
    (prior <|> ((xs.flatMap Node.preorder).find? (Node.isImportMeta src)).map some)

theorem selectedIndicator_nil (src : Source) (prior : Option (Option Node)) :
    selectedIndicator src prior [] = prior := by cases prior <;> rfl

theorem selectedIndicator_cons (src : Source) (prior : Option (Option Node))
    (x : Node) (xs : List Node) :
    selectedIndicator src prior (x :: xs) =
      if (inspect src x).explicit then some (some x)
      else selectedIndicator src (prior <|> (inspect src x).tree.meta) xs := by
  simp only [selectedIndicator, List.find?_cons, List.flatMap_cons, List.find?_append,
    or_map, inspect, «meta»]
  by_cases he : x.explicitModule = true
  · simp only [he]; rfl
  · simp only [Bool.eq_false_iff.mpr he]
    cases prior <;> rfl

theorem selectedIndicator_initial (src : Source) (xs : List Node) :
    selectedIndicator src none xs = (fileModuleIndicator src xs).map some := by
  unfold selectedIndicator fileModuleIndicator moduleIndicator
  cases xs.find? Node.explicitModule <;> rfl

end FileSignal

end Spec.TypeScript.Full
