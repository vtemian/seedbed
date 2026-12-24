import Proofs.TypeScript.Parser.DriverPostfixAppend
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix.Path

open Spec.TypeScript

variable {p : Path} {t u : full.Parser}

def IndexRel (p : Path) (u : full.Parser) : Option full.Parsed → Option Full.Node → Prop
  | none, none => True
  | some item, some node => full.Means p.source u item.id node
  | _, _ => False

theorem Ready.bracket_spec (h : p.Ready t) (recur : p.Recur) (x : token.Token)
    (pos : Usize) (item : Option full.Parsed) (node : Option Full.Node)
    (tr : Initial.Derivation) (grow : full.Extends t u)
    (progress : p.cursor < pos.val ∧ pos.val ≤ p.source.length)
    (rel : p.IndexRel u item node)
    (tokens : seedbed_typescript.trace.view u.log.entries = seedbed_typescript.trace.view t.log.entries ++ Full.HintReport.atom (specToken x) ++ tr.observed) :
    p.advance (bracket p.src u p.input pos item) ⦃ next out =>
      p.sends (Full.postfixClose p.cursor (specToken x) node tr
        (Full.typeCloseReply p.source p.ctx pos.val .rightBracket)) next out ⦄ := by
  have probe : p.head.inner.context.type_probe = p.ctx.flags.typeProbe := by
    simp only [p.context]
    rfl
  have mode := h.mode.trans (congrArg specMode grow.1.symm)
  obtain ⟨⟨r, v⟩, eq, more, post⟩ := file.result_of_spec
    (type_close.read_spec p.src u pos .RightBracket p.ctx mode grow.2.1 progress.2)
  simp only [show specTokenKind .RightBracket = .rightBracket by rfl] at post
  have ext := grow.trans more
  have reduce : bracket p.src u p.input pos item =
      (match (generalizing := false) r with
      | .Err e => ok (core.result.Result.Err e, v)
      | .Ok stop =>
        match (generalizing := false) item with
        | none => append v p.input stop (.ArrayType p.left.id)
        | some i => append v p.input stop (.IndexedAccessType p.left.id i.id)) := by
    simp only [bracket, probe, eq, Std.bind_ok]
    cases r <;> cases item <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [reduce]
  cases r with
  | Err e =>
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    all_goals
      simp only [advance, Std.bind_ok, failed]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨h.ext.trans ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨right, _, last, hit, ⟨ending, rfl, lo, hi⟩, seen⟩ := post
    have progress' := And.intro (Nat.lt_of_lt_of_le progress.1 lo) hi
    let label := if node.isSome then "indexed" else "array"
    let marks : List Initial.Mark := ⟨.postfix_type, label, p.cursor, stop.val⟩ ::
      (tr.marks ++ last.marks)
    let trace : Initial.Derivation := ⟨specToken x :: (tr.tokens ++ last.tokens), marks⟩
    have log : seedbed_typescript.trace.view v.log.entries = seedbed_typescript.trace.view t.log.entries ++ trace.observed := by
      simp [seen, tokens, trace, marks]
    rw [hit, Full.postfixClose, ending]
    cases item with
    | none =>
      cases node with
      | some => exact False.elim rel
      | none =>
        exact h.append_spec recur stop (.bracket ⟨none, stop.val⟩) _ trace ext progress' rfl log
          (h.array_projects ext progress')
    | some parsed =>
      cases node with
      | none => exact False.elim rel
      | some value =>
        have index : full.Means p.source v parsed.id value :=
          full.Means.grow (show full.Means p.source u parsed.id value from rel) more.2.2.1
        exact h.append_spec recur stop (.bracket ⟨some value, stop.val⟩) _ trace ext progress' rfl log
          (h.index_projects (item := parsed) ext progress' index)

theorem Ready.index_spec (h : p.Ready t) (recur : p.Recur) (x : token.Token)
    (grow : full.Extends t u)
    (progress : p.cursor < x.span.stop.val ∧ x.span.stop.val ≤ p.source.length)
    (tokens : u.log.entries = t.log.entries ++ [trace.blank x]) :
    p.sends (Full.postfixApply p.source p.ctx p.cursor p.read (specToken x) .index)
      (.Call (.Node .«Type») { p.head.inner with pos := x.span.stop }
        (.Types (.Index p.input x.span.stop))) u := by
  let child := { p.head.inner with pos := x.span.stop }
  have mode := h.mode.trans (congrArg specMode grow.1.symm)
  apply Delivers.call (Nat.lt_succ_self _)
    (p.children u child (.Node .«Type») p.ctx rfl mode p.context grow.2.1)
  intro r v post
  change dispatch.StagePost (dispatch.CursorValue p.source x.span.stop.val) u r v (p.read .type p.ctx x.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have ext := grow.trans more
  simp only [resume, resume_type, Full.postfixApply, Full.postfixIndex,
    show (specToken x).span.stop = x.span.stop.val by rfl]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_index, p.saved]
      apply cursor_pending_spec p.valid (h.ext.trans ext)
      rw [reply.2]
      rfl
    | Parse e =>
      cases e <;> simp only [after_index, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨h.ext.trans ext, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨index, _, tr, hit, ok, seen⟩ := reply
    have bounds := Full.Read.incremental_progress (r := .type) rfl progress.2 hit
    obtain ⟨item, unpacked, valid⟩ := driver.cursor.unpack_spec ok bounds.1.le
    rw [valid.end_eq] at bounds
    rw [hit, valid.end_eq]
    simp only [after_index, unpacked, Std.bind_ok]
    exact h.bracket_spec recur x item.stop (some item.node) (some index) tr ext
      ⟨Nat.lt_trans progress.1 bounds.1, bounds.2⟩ valid.node_rel.2.2 (by simp [seen, tokens])

end seedbed_typescript.parser.driver.type_postfix.Path
