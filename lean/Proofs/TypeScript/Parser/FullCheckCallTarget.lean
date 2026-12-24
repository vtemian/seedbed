import Proofs.TypeScript.Parser.FullCheckDispatch
import Proofs.TypeScript.Parser.DriverHeritageKind
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

abbrev Types := Option (Initial.Items Full.Node)

def focus (head : Full.Node) (q : Option Full.Node) : Types → Full.Node × Types
  | none => head.callTarget q
  | some ts => (head, some ts)

def Chosen (src : Source) (x : SourceFile) (pair : Full.Node × Types)
    (r : NodeId × Option Items) : Prop :=
  Means src x.parser r.1 pair.1 ∧ DataRel src x (.Many r.2) (.many pair.2)

private theorem unsplit (n : Full.Node) (h : decide (n.kind = .expressionWithTypeArguments) = false) :
    n.callTarget none = (n, none) := by
  obtain ⟨_, k, fs, _⟩ := n
  cases k <;> first | rfl | contradiction

private def callBase : Kind → Option (NodeId × Option Items)
  | .HeritageBase key => some (key, none)
  | .ExpressionWithTypeArguments key args => some (key, some args)
  | _ => none

private theorem callBase_eq {s : Parser} {node : Node} (read : s.node i = ok (some node)) :
    (part.call.target s i none none, driver.heritage.instantiated s i) =
      (ok ((callBase node.kind).getD (i, none)), ok (callBase node.kind).isSome) := by
  simp only [part.call.target, driver.heritage.instantiated, core.option.Option.is_some,
    Std.bind_ok, read]
  generalize node.kind = k
  cases k <;> rfl

theorem target_none (head : Means src x.parser i v) :
    part.call.target x.parser i none none ⦃ r => Chosen src x (v.callTarget none) r ⦄ := by
  obtain ⟨node, look, decode⟩ := head.lookup
  obtain ⟨found, read, rfl⟩ := parser.file.result_of_spec (Parser.node_spec x.parser i)
  rw [look] at read
  have tag := driver.heritage.instantiated_spec head
  obtain ⟨step, seen⟩ := Prod.mk.inj (callBase_eq read)
  rw [step, WP.spec_ok]
  cases base : callBase node.kind with
  | none =>
    rw [seen, base, WP.spec_ok] at tag
    rw [unsplit _ tag.symm]
    exact ⟨head, .absent⟩
  | some pair =>
    have d : Decoded src x i node v := ⟨look, decode⟩
    unfold callBase at base
    split at base
    next key eq =>
      cases base
      simp only [decodeNode, d.bounds, eq] at decode
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp decode
      exact ⟨prior x src i hk, .absent⟩
    next key args eq =>
      cases base
      simp only [decodeNode, d.bounds, eq] at decode
      obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp decode
      obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp rest
      exact ⟨prior x src i hk, .many (CoversIds.many (prior x src i) ha)⟩
    next => contradiction

theorem target_spec {q : Option NodeId} {question : Option Full.Node}
    {ts : Option Items} {tys : Types} (head : Means src x.parser i v)
    (marker : Child src x (maybe q) question)
    (typed : DataRel src x (.Many ts) (.many tys)) :
    part.call.target x.parser i q ts ⦃ r => Chosen src x (focus v question tys) r ⦄ := by
  cases typed with
  | many good => exact (WP.spec_ok _).mpr ⟨head, .many good⟩
  | absent =>
    cases q with
    | none =>
      cases marker
      exact target_none head
    | some id =>
      cases marker
      exact (WP.spec_ok _).mpr ⟨head, .absent⟩

theorem call_rows {t : Table} {types : Option Items} {args : Items} {a : Full.Access}
    (h : resolveAccess src t (.Call types args) = some a) :
    ∃ ts xs, resolveOptionalItems src t types = some ts ∧ resolveItems src t args = some xs ∧
      ∀ flags q head stop, Full.Suffix.build flags q head ⟨a, stop⟩ =
        Full.Node.mk ⟨head.span.start, stop⟩ .callExpression
          (.child (focus head q ts).1 (.optional q
            (.optionalMany (focus head q ts).2 (.many xs .nil)))) flags := by
  cases types with
  | none =>
    obtain ⟨xs, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨none, xs, rfl, ok, by intros; rfl⟩
  | some ys =>
    obtain ⟨ts, read, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, ok, rfl⟩ := Option.map_eq_some_iff.mp rest
    exact ⟨some ts, xs, by simp [resolveOptionalItems, read], ok, by intros; rfl⟩

theorem tagged_rows {t : Table} {types : Option Items} {tpl : NodeId} {a : Full.Access}
    (h : resolveAccess src t (.Tagged types tpl) = some a) :
    ∃ ts raw, resolveOptionalItems src t types = some ts ∧ resolve t tpl = some raw ∧
      ∀ flags q head stop, Full.Suffix.build flags q head ⟨a, stop⟩ =
        Full.Node.mk ⟨head.span.start, stop⟩ .taggedTemplateExpression
          (.child (focus head q ts).1 (.optional q
            (.optionalMany (focus head q ts).2 (.child raw .nil)))) flags := by
  cases types with
  | none =>
    obtain ⟨child, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨none, child, rfl, ok, by intros; rfl⟩
  | some ys =>
    obtain ⟨ts, read, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨child, ok, rfl⟩ := Option.map_eq_some_iff.mp rest
    exact ⟨some ts, child, by simp [resolveOptionalItems, read], ok, by intros; rfl⟩

end seedbed_typescript.parser.full.check_view
