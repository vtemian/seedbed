import Proofs.TypeScript.Parser.FullSignalScan
import Proofs.TypeScript.Parser.FullFileRelation
import Spec.TypeScript.Full.FileChoices
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

abbrev ReadChoice := Full.FileSignal.Choice (Option Full.Node)

def Accumulator.view (src : Source) (s : Parser) (a : Accumulator) : ReadChoice :=
  let out := decode src s.nodes.val
  ⟨a.direct.map (resolve out), a.meta.map (resolve out), a.possible, a.candidates.val⟩

abbrev Scanned (src : Source) (s : Parser) (t : Table) :=
  Valid src (decode src s.nodes.val) t (decode src s.nodes.val)

def extended (a : Accumulator) (r : Row) (id : NodeId) (retry : Bool)
    (cs : alloc.vec.Vec Bool) : Accumulator :=
  ⟨a.direct <|> (if r.explicit then some id else none), a.meta <|> r.tree.meta,
    a.possible || retry || (r.passes && r.tree.possible), cs⟩

private theorem extended_view (src : Source) (s : Parser) (a : Accumulator)
    (r : Row) (id : NodeId) (retry : Bool) (cs : alloc.vec.Vec Bool)
    (pushed : cs.val = a.candidates.val ++ [retry || (r.tree.possible && !r.active)]) :
    (extended a r id retry cs).view src s =
      (a.view src s).append (mark (resolve (decode src s.nodes.val) id)
        (r.view (decode src s.nodes.val)) retry) := by
  simp only [Accumulator.view, extended, view_first, pushed, Full.FileSignal.Choice.append,
    mark, Row.view, Flow.view, Full.FileSignal.Row.child, Bool.or_assoc]
  by_cases h : r.explicit = true <;> simp only [h, ↓reduceIte] <;> rfl

private theorem append_eq (t : Table) (a : Accumulator) (x : file.FirstElement) :
    append a t x = (do
      let r := lookup t x.item.id
      let retry := x.diagnostic.isSome
      let cs ← alloc.vec.Vec.push a.candidates (retry || (r.tree.possible && !r.active))
      ok (extended a r x.item.id retry cs)) := by
  rw [append, get_eq, Std.bind_ok]
  generalize lookup t x.item.id = r
  have retry : core.option.Option.is_some x.diagnostic = x.diagnostic.isSome := by
    cases x.diagnostic <;> rfl
  simp only [first_eq, Std.bind_ok, extended, retry]
  by_cases h : r.explicit = true <;> simp only [h, ↓reduceIte, Std.bind_ok]
  all_goals
    cases x.diagnostic.isSome <;> cases a.possible <;> cases r.passes <;>
      cases r.tree.possible <;> simp [Std.bind_ok]

variable {src : Source} {s : Parser} {t : Table} {kind : Spec.TypeScript.FileKind}

theorem append_spec (a : Accumulator) (x : file.FirstElement) (e : Full.FirstElement src kind)
    (seen : Scanned src s t) (valid : x.Valid src s e)
    (room : a.candidates.val.length < Usize.max) :
    append a t x ⦃ b => b.view src s = (a.view src s).append (selectFirst [e]) ∧
      b.candidates.val.length = a.candidates.val.length + 1 ⦄ := by
  rw [append_eq]
  let r := lookup t x.item.id
  let value := x.diagnostic.isSome || (r.tree.possible && !r.active)
  apply WP.spec_bind (alloc.vec.Vec.push_spec a.candidates value room)
  intro cs pushed
  rw [WP.spec_ok]
  constructor
  · have found : resolve (decode src s.nodes.val) x.item.id = some e.item.node := valid.node.2.2
    rw [extended_view src s a r x.item.id x.diagnostic.isSome cs pushed, selectFirst_one,
      valid.diagnostic.isSome, seen _ _ found, found]
  · simp [extended, pushed]

end seedbed_typescript.parser.full.file_module
