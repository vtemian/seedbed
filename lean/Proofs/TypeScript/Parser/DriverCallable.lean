import Proofs.TypeScript.Parser.DriverReady
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

def EntrySpec (owner : Rule)
    (invoke : Slice U8 → full.Parser → full.Request → Result (Reply × full.Parser)) : Prop :=
  ∀ (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context),
    ctx.mode = specMode s.mode → EntryContext (specSource src) s owner q.context ctx → s.log.Valid → U32.max < Usize.max →
    invoke src s q ⦃ r out =>
      dispatch.CompletePost (EntryRel (specSource src) q.pos.val owner) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val owner ctx q.pos.val) ⦄

def CallableEntry (owner : Rule) (k : rule.Rule) : Prop :=
  rule.decode k = owner ∧ EntrySpec owner (fun src s q => probe_incremental src s q k)

theorem callable_iff (owner : Rule) (k : rule.Rule) :
    CallableEntry owner k ↔ rule.encode owner = some k := by
  rw [rule.encode_iff]
  constructor
  · exact fun entry => entry.1
  · rintro rfl
    exact ⟨rfl, fun src s q => probe_complete_spec src s q k⟩

theorem callable_exact (owner : Rule) :
    (Full.grammar owner).isSome = true ↔
      ∃ k, CallableEntry owner k ∧ ∀ j, CallableEntry owner j → j = k := by
  rw [← rule.encode_available, Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, (callable_iff owner k).mpr hk, ?_⟩
    intro j other
    exact Option.some.inj (((callable_iff owner j).mp other).symm.trans hk)
  · rintro ⟨k, entry, _⟩
    exact ⟨k, (callable_iff owner k).mp entry⟩

theorem raw_file_callable : CallableEntry .file (.Items .File) :=
  (callable_iff _ _).mpr rfl

theorem source_file_separate (k : rule.Rule) : ¬CallableEntry .source_file k := by
  rw [callable_iff]
  intro eq
  cases eq

end seedbed_typescript.parser.driver
