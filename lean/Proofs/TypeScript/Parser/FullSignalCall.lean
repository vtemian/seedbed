import Proofs.TypeScript.Parser.FullSignalFamily
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem target_none (src : Source) (n : Full.Node) :
    (Full.FileSignal.inspect src n).child =
      (Full.FileSignal.inspect src (n.callTarget none).1).child.join
        (optMany src (n.callTarget none).2) := by
  have trivialCase (v : Full.Node) (hv : v.callTarget none = (v, none)) :
      (Full.FileSignal.inspect src v).child =
        (Full.FileSignal.inspect src (v.callTarget none).1).child.join
          (optMany src (v.callTarget none).2) := by
    rw [hv]
    exact (Full.FileSignal.Flow.join_empty _).symm
  cases n with
  | mk span kind fields flags =>
    cases kind <;> try exact trivialCase _ rfl
    cases fields
    case child a tail =>
      cases tail
      case optionalMany types rest =>
        cases rest
        erw [inspect_mk]
        simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_append,
          optional_many, fields_nil, Full.FileSignal.Flow.join_empty]
        rfl

variable {src : Source} {t : Table} {table out : full.Table}

private theorem suffix_view (v : Full.Node) (question : Option Full.Node)
    (flags : Full.Flags) (stop : Nat) (q : Option NodeId) (part : Access) (action : Full.Access)
    (h : Valid src out t table) (hq : resolveOptional table q = some question)
    (ha : resolveAccess src table part = some action) :
    Full.FileSignal.inspect src (Full.Suffix.build flags question v ⟨action, stop⟩) =
      let f := (Full.FileSignal.inspect src v).child.join ((readAccess t q part).view out)
      (⟨f, .empty, .plain, flags.awaitContext, true, true, false⟩ : ReadRow) := by
  cases part with
  | Element i | Property i =>
    obtain ⟨x, hit, rfl⟩ := Option.map_eq_some_iff.mp ha
    simp only [Full.Suffix.build, readAccess, view_join, h.optional hq, view_name,
      view_child, h _ _ hit]
    erw [inspect_mk]
    simp [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_append,
      fields_optional, fields_nil, Full.FileSignal.Flow.join_empty, optFlow]
    rfl
  | NonNull =>
    cases ha
    simp only [Full.Suffix.build, readAccess, view_zero, Full.FileSignal.Flow.join_empty]
    erw [inspect_mk]
    simp [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_nil,
      Full.FileSignal.Flow.join_empty]
    rfl
  | Call ts args =>
    cases ts with
    | none =>
      obtain ⟨xs, hit, rfl⟩ := Option.map_eq_some_iff.mp ha
      simp only [Full.Suffix.build, readAccess, view_join, h.optional hq, h.items hit,
        optBundle, Option.map_none, Option.getD_none, view_zero, Full.FileSignal.Flow.empty_join]
      cases question
      case' none => rw [target_none src v, Full.FileSignal.Flow.join_assoc]
      all_goals
        erw [inspect_mk]
        simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_append,
          fields_optional, fields_many, optional_many, fields_nil, Full.FileSignal.Flow.join_empty,
          Full.FileSignal.Flow.empty_join, optFlow]
        rfl
    | some types =>
      obtain ⟨ys, ht, rest⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨xs, hit, rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [Full.Suffix.build, readAccess, view_join, h.optional hq, h.items hit,
        optBundle, Option.map_some, Option.getD_some, h.items ht]
      erw [inspect_mk]
      simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_append,
        fields_optional, fields_many, optional_many, fields_nil, Full.FileSignal.Flow.join_empty, optFlow]
      rfl
  | Tagged ts tag =>
    cases ts with
    | none =>
      obtain ⟨x, hit, rfl⟩ := Option.map_eq_some_iff.mp ha
      simp only [Full.Suffix.build, readAccess, view_join, h.optional hq, h.child hit,
        optBundle, Option.map_none, Option.getD_none, view_zero, Full.FileSignal.Flow.empty_join]
      cases question
      case' none => rw [target_none src v, Full.FileSignal.Flow.join_assoc]
      all_goals
        erw [inspect_mk]
        simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_append,
          fields_optional, optional_many, fields_nil, Full.FileSignal.Flow.join_empty,
          Full.FileSignal.Flow.empty_join, optFlow]
        rfl
    | some types =>
      obtain ⟨ys, ht, rest⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨x, hit, rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [Full.Suffix.build, readAccess, view_join, h.optional hq, h.child hit,
        optBundle, Option.map_some, Option.getD_some, h.items ht]
      erw [inspect_mk]
      simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_cons, fields_append,
        fields_optional, fields_many, optional_many, fields_nil, Full.FileSignal.Flow.join_empty, optFlow]
      rfl

theorem inspect_call {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .call) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, at_optional_items, at_child, at_items, access_eq, join_eq, ordinary_eq,
        Std.bind_ok, WP.spec_ok]
    case Optional =>
      obtain ⟨v, sn, rest⟩ := Option.bind_eq_some_iff.mp hd
      split at rest
      · obtain ⟨q, hq, next⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp next
        rw [view_row, view_join, h.child sn, suffix_view _ _ _ _ _ _ _ h hq ha]
        rfl
      · contradiction
    case CallExpression | TaggedTemplateExpression | NewExpression =>
      obtain ⟨v, sn, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hit, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [view_row, view_join, h.child sn, target_none _ v, Full.FileSignal.Flow.join_assoc]
      first | rw [h.child hit] | rw [h.items hit] | rw [h.optional_items hit]
      erw [inspect_mk]
      simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_append, fields_cons,
        fields_many, optional_many, fields_nil, Full.FileSignal.Flow.join_empty, optMany]
      rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
