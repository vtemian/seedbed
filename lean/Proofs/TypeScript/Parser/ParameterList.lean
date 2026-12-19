import Proofs.TypeScript.Parser.Annotation
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

private theorem parameter_list_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parameter_list_body src s pos depth ⦃ r out =>
      DelimitedPost (specSource src) false s r out
        (parameterListReply (specSource src) ⟨specMode s.mode⟩ depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold parameter_list_body parameterListReply
  apply Post.bind (Parser.parser_take_spec s src pos .Normal .LeftParen h .parameter_list call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left t l _ ht vt _ _ ⟨hl, _, he⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  have hid : t.ident src left.stop ⦃ r out => NodePost (specSource src) t r out
      (eval (specSource src) call ⟨specMode t.mode⟩ left.stop.val
        (Initial.ident (r := .parameter_list))) ⦄ := by
    apply WP.spec_mono (Parser.parser_ident_spec t src left.stop vt h32 .parameter_list call)
    rintro ⟨_, _⟩ hi
    exact hi.toNode
  apply Post.bind hid
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro p u n tr hu vu _ hr ⟨hs, hn⟩
  have hb := (eval_safe (run_safe grammar (specSource src) depth.val)
    (Initial.ident (r := .parameter_list)) ⟨specMode t.mode⟩ left.stop.val he n _ tr hr).bounds
  simp [← hu]
  apply Post.bind (optional_annotation_spec src u p.span.stop depth vu hb.2 h32)
  · intro e v
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro ⟨stop, annot⟩ v opt _ hv vv ha _ ⟨hlo, hhi, hopt⟩
  simp [← hv]
  apply Post.bind (Parser.parser_take_spec v src stop .Normal .RightParen vv .parameter_list call)
  · intro e w
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right w r _ _ vw hw _ ⟨hrr, _, _⟩
  simp
  obtain ⟨_, _, hd⟩ := hn.lookup
  have hb' := (decodeNode_span hd).2.1
  rw [hs] at hb'
  have hstart : p.span.start.val ≤ stop.val := Nat.le_trans hb' hlo
  have hname := hn.grow (b := w.arena) (ha.trans hw)
  have harg := resolve_option_grow hopt hw
  let value := Node.mk ⟨p.span.start.val, stop.val⟩ (.parameter n opt)
  step with Parser.parser_node_spec w { p.span with stop } (.Parameter p.id annot) h32
    as ⟨res, out, ho⟩
  rcases ho with ⟨rfl, rfl, hsize⟩ | ⟨id, rfl, hi, _, hm, ht, hnodes⟩
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨rfl, vw, by simp, by simp, Or.inl hsize⟩
  · have hval : Means (specSource src) out.arena id value := by
      unfold Means at hname ⊢
      rw [hnodes, resolve_push _ _ hi]
      simp [decodeNode, hstart, hhi, decodeKind, hname, harg, value, specSpan]
    simp
    step with parser.Delimited.single_spec (t := out) (specSource src) left right stop false
      hval (hb.1.trans hlo) hhi as ⟨list, hd, hend⟩
    refine ⟨hm, ht ▸ vw, by rw [hnodes]; exact List.prefix_append .., by rw [ht],
      _, {}, ?_, hd, by simp [ht]⟩
    simp only [hl, hrr, hs, specSpan, hend]

theorem parse_parameter_list_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_parameter_list src s pos depth ⦃ r out =>
      DelimitedPost (specSource src) true s r out
        (run grammar (specSource src) depth.val .parameter_list ⟨specMode s.mode⟩ pos.val) ⦄ := by
  unfold parse_parameter_list
  split
  next hz =>
    subst depth
    simp [DelimitedPost, Post, run, h]
  next hz =>
    step as ⟨saved, hs⟩
    subst saved
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_parameter_list]
    step with parameter_list_body_spec src s pos d h h32 as ⟨r, t, hp⟩
    have hm := hp.mark .parameter_list "parameters" pos.val
    cases r with
    | Ok p =>
      simp
      exact hm.close (by simp)
    | Err e =>
      cases e with
      | Miss =>
        simp
        step with hm.rollback h as ⟨log, hl⟩
        exact hl
      | Lexical _ | SyntaxError _ | Exhausted | TooLarge =>
        simp
        exact hm.close (by simp)

end seedbed_typescript.parser.types
