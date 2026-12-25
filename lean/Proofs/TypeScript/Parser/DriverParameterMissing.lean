import Proofs.TypeScript.Parser.DriverParameterQuestion
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript

abbrev nameResult (src : reader.Input) (s : full.Parser) (base : Prefix) (ctx : Initial.Context)
    (mods : Option (Initial.Items Full.Node)) (dots : Option Full.Node)
    (pos : Nat) (first rest : Initial.Derivation) (answer : Initial.Reply Full.Node) : Post :=
  result src s mods first (Full.parameterContinue src.spec (read src base.q.depth.val)
    ctx pos (Full.parameterPair dots rest (Full.parameterReadName ctx dots base.q.pos.val answer)))

variable {src : reader.Input} {s t : full.Parser} {ctx : Initial.Context}
  {mods : Option (Initial.Items Full.Node)} {dots : Option Full.Node}
  {base : Prefix} {binding : Full.Node} {p : full.Parsed}

theorem named_spec [src.Fresh] (pos : Nat) (first rest last : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src base.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : base.Valid src.spec s t ctx mods dots)
    (rel : full.NodeRel src.spec t p binding p.span.stop.val)
    (le : base.q.pos.val ≤ p.span.stop.val)
    (ht : seedbed_typescript.trace.view t.log.entries =
      seedbed_typescript.trace.view s.log.entries ++ first.observed ++ rest.observed ++ last.observed) :
    question src t base p ⦃ next u => Delivers src (base.q.depth.val + 1)
      (result src s mods first (Full.parameterContinue src.spec (read src base.q.depth.val)
        ctx pos (Full.parameterPair dots rest (.hit binding p.span.stop.val last)))) next u ⦄ := by
  let trace := { (rest.append last) with marks :=
    ⟨.parameter, "binding", pos, p.span.stop.val⟩ :: (rest.append last).marks }
  rw [Full.parameterPair, Full.parameterContinue, result_prepend]
  exact question_spec (first.append trace) h h32 ih hm ext valid rel le
    (by simp [ht, trace, Initial.Derivation.append])

private theorem absent_eq (valid : base.Valid src.spec s t ctx mods dots) :
    core.option.Option.is_none base.dots = dots.isNone := by
  have rest := valid.rest
  cases hd : base.dots <;> cases dots <;> first | rfl | (rw [hd] at rest; exact False.elim rest)

theorem missing_spec [src.Fresh] (pos : Nat) (first rest : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src base.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : base.Valid src.spec s t ctx mods dots)
    (ht : seedbed_typescript.trace.view t.log.entries =
      seedbed_typescript.trace.view s.log.entries ++ first.observed ++ rest.observed) :
    missing src t base ⦃ next u => Delivers src (base.q.depth.val + 1)
      (nameResult src s base ctx mods dots pos first rest (.fail .miss)) next u ⦄ := by
  have probe : base.q.context.type_probe = ctx.flags.typeProbe := by rw [valid.context]; rfl
  unfold missing
  rw [absent_eq valid]
  cases dots with
  | none =>
    simp only [Option.isNone, ↓reduceIte, valid.front.1]
    apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
    rintro log ⟨hv, _, tokens⟩
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨⟨ext.1, hv, ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩
  | some dot =>
    simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte, probe]
    cases test : ctx.flags.typeProbe with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
      simp [full.FailurePost, Full.parameterReadName,
        Full.parameterRequired, test, Full.parameterPair, Full.parameterContinue,
        Full.parameterBindingReply, Initial.prependReply]
    | true =>
      simp only [↓reduceIte]
      let vname := Full.Node.inContext ctx ⟨base.q.pos.val, base.q.pos.val⟩ .identifier (.derived .nil)
      let n : full.Node := ⟨⟨base.q.pos, base.q.pos⟩, base.q.context, .Identifier⟩
      have decode : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
          n = some vname := by
        unfold n
        rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) valid.hi), valid.context]
        rfl
      apply WP.spec_bind (push_spec ext.2.1 h32 decode rfl)
      rintro ⟨r, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨v, rfl, rel⟩)⟩
      · simp only [failed, Std.bind_ok]
        change ok (Step.Done (.Err (.Parse .TooLarge)), u) ⦃ next v => _ ⦄
        rw [WP.spec_ok]
        exact Delivers.done ⟨ext.trans more, Or.inl size⟩
      have cursor : base.q.pos.val = v.span.stop.val := rel.1
      have answer : Full.parameterReadName ctx (some dot) base.q.pos.val (.fail .miss) =
          .hit vname v.span.stop.val {} := by
        simp [Full.parameterReadName, Full.parameterRequired, test, vname, cursor]
      rw [nameResult, answer]
      exact named_spec pos first rest {} h h32 ih (hm.trans (congrArg specMode more.1.symm))
        (ext.trans more) (valid.grow more) (p := v) (binding := vname) ⟨rfl, rel.2⟩
        cursor.le (by simp [same, ht])

end seedbed_typescript.parser.driver.parameter_binding
