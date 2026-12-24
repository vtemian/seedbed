import Proofs.TypeScript.Parser.FullCheckDecoded
import Proofs.TypeScript.Lexical.Resume
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

def DirectResult (src : Source) (x : SourceFile) (i : NodeId) (raw : Node) (v : Full.Node) : Prop :=
  (ordinary raw ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄) ∧
  ∀ k : Usize, direct raw i k ⦃ r => Read src x r (fields v)[k.val]? ⦄

theorem direct_intro {fs : List Field}
    (rows : BySlot (direct raw i) fs)
    (header : ordinary raw ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄)
    (plan : Plan src x fs (fields v)) : DirectResult src x i raw v :=
  ⟨header, plan.read rows⟩

theorem optional_one_eq (role : Usize) (child : Option NodeId) :
    (do let value ← handle child; let f ← one role value; ok (some f)) =
      ok (some ⟨role, .One (maybe child)⟩) := by
  simp only [handle_eq, one, Std.bind_ok]

theorem optional_many_eq (role : Usize) (xs : Option Items) :
    (do let f ← layouts.optional_many role xs; ok (some f)) = ok (some ⟨role, .Many xs⟩) := by
  cases xs <;> simp only [layouts.optional_many, many, Std.bind_ok]

theorem lowered {k : token.TokenKind} {t : TokenKind} (h : specTokenKind k = t) :
    k = token.TokenKind.ofNat t.ctorIdx := by
  subst t
  cases k <;> rfl

end seedbed_typescript.parser.full.check_view
