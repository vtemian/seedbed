import Proofs.TypeScript.Check.FullLoopAwait
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.loop_head

open Spec.TypeScript
open parser.full check_stack check_view source_file

private theorem identifier_eq (tag : Tag) : identifier tag = ok (tag.view == .identifier) := by
  cases tag <;> rfl

private theorem for_in_eq (tag : Tag) : for_in tag = ok (tag.view == .forInStatement) := by
  cases tag <;> rfl

private theorem literal_eq (tag : Tag) :
    literal tag = ok (tag.view == .objectLiteralExpression || tag.view == .arrayLiteralExpression) := by
  cases tag <;> rfl

private theorem pattern_eq (tag : Tag) : pattern tag = ok tag.view.bindingPattern := by
  cases tag <;> rfl

private theorem spelling (src : Slice U8) (range : text.Span) :
    check_keys.spells src range .Scalar
      (Array.to_slice (Array.make 5#usize [97#u8, 115#u8, 121#u8, 110#u8, 99#u8])) ⦃ r =>
        r = (replayName (specSource src) range.start.val range.stop.val ==
          some (Initial.ascii "async")) ⦄ :=
  check_keys.spells_spec src range .Scalar _

variable {src : Source} {x : SourceFile} {n : Full.Node} {init : Option Handle}

theorem async_name_spec (bytes : Slice U8) (all : Complete (specSource bytes) x)
    {info : Header} (hdr : HeaderRel info n)
    (found : ChildView (specSource bytes) x init (Full.LoopCheck.initial n)) :
    async_name bytes x info init ⦃ r =>
      r.map specSpan = Full.LoopCheck.asyncResult (specSource bytes) n ⦄ := by
  simp only [async_name, for_of_eq, hdr.tag, await_eq hdr, Std.bind_ok, lift,
    Full.LoopCheck.asyncResult, Full.LoopCheck.asyncGuard]
  cases n.kind == .forOfStatement with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.flags.awaitContext with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      generalize Full.LoopCheck.initial n = maybeInit at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some _ child present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨word, rfl, key⟩
        simp only [identifier_eq, key.tag, Std.bind_ok]
        change _ ⦃ r => r.map specSpan = (do
          guard (child.identifierIs (specSource bytes) "async")
          return child.span) ⦄
        rw [Full.Node.identifierIs, ← key.span]
        cases child.kind == .identifier with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (spelling bytes word.span)
          intro hit he
          rw [← he]
          cases hit <;> exact (WP.spec_ok _).mpr rfl

theorem destructured_spec (all : Complete src x) {info : Header} (hdr : HeaderRel info n)
    (found : ChildView src x init (Full.LoopCheck.initial n)) :
    destructured x info.tag init ⦃ r => r.map specSpan = Full.LoopCheck.destructure n ⦄ := by
  simp only [destructured, for_in_eq, hdr.tag, Std.bind_ok, Full.LoopCheck.destructure]
  cases n.kind == .forInStatement with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    generalize Full.LoopCheck.initial n = maybeInit at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some _ child present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨value, rfl, valid⟩
      change _ ⦃ r => r.map specSpan = Full.LoopCheck.pattern child ⦄
      simp only [literal_eq, valid.tag, Std.bind_ok, Full.LoopCheck.pattern]
      cases child.kind == .objectLiteralExpression || child.kind == .arrayLiteralExpression with
      | true => exact (WP.spec_ok _).mpr (congrArg some valid.span)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (roles.first_spec (key := 31#usize) (role := "declarations")
          all present rfl)
        intro decl member
        generalize child.atRole "declarations" = parentEntry at member ⊢
        cases member with
        | none => exact (WP.spec_ok _).mpr rfl
        | @some _ d here =>
          apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all here rfl)
          intro key observed
          simp only [Option.bind_eq_bind, Option.bind_some]
          generalize d.atRole "name" = id at observed ⊢
          cases observed with
          | none => exact (WP.spec_ok _).mpr rfl
          | @some _ id bound =>
            simp only [pattern_eq, bound.tag, Std.bind_ok, Option.bind_some]
            cases id.kind.bindingPattern with
            | false => exact (WP.spec_ok _).mpr rfl
            | true => exact (WP.spec_ok _).mpr (congrArg some bound.span)

end seedbed_typescript.check.loop_head
