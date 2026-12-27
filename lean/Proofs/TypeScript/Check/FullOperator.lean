import Proofs.TypeScript.Check.FullOperatorTag
import Proofs.TypeScript.Check.FullOperatorCoalescing
import Proofs.TypeScript.Check.FullOperatorDeletion
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperatorCheck

structure Slots.Rel (r : Slots) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  coalesce : r.coalescing.map specSpan = Full.OperatorCheck.coalescing.run env v
  tag : r.optional_tag.map specSpan = optionalTag.run env v
  operand : r.delete_operand.map specSpan = deleteOperand.run env v
  property : r.delete_private.map specSpan = deletePrivate.run env v

theorem check_operator_check_using (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete (specSource src) x) (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_operator_check src x h info s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_operator_check]
  apply WP.spec_bind (nullish.check_spec all incoming hdr path env)
  intro mixed h1
  apply WP.spec_bind (optional_tag_spec all incoming hdr env (Full.CheckCursor.path fs))
  intro tag h2
  apply WP.spec_bind (deletion_spec src all incoming hdr path env bytes kind false)
  intro ordinary h3
  apply WP.spec_bind (deletion_spec src all incoming hdr path env bytes kind true)
  intro priv h4
  exact (WP.spec_ok _).mpr ⟨h1, h2, h3, h4⟩

end seedbed_typescript.check.operator
