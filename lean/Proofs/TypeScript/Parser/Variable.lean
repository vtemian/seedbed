import Proofs.TypeScript.Parser.Annotation
import Proofs.TypeScript.Parser.Expressions
import Proofs.TypeScript.Parser.VariableEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.«variable»

open Spec.TypeScript Spec.TypeScript.Initial

theorem parse_variable_statement_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_variable_statement src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .variable_statement (.root (specMode s.mode)) pos.val) ⦄ := by
  unfold parse_variable_statement
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    let call := run grammar (specSource src) d.val
    rw [he, run_variable]
    apply WP.spec_mono (P₀ := fun p => NodePost (specSource src) s p.1 p.2
      (variableReply (specSource src) (.root (specMode s.mode)) d.val pos.val))
    swap
    · rintro ⟨_, _⟩ hp
      apply Post.mark
      exact hp
    unfold variableReply
    apply Post.bindCommitted (Parser.parser_take_spec s src pos .Normal .KwConst h .variable_statement call)
    · intro _ _
      apply bindReply_ne_miss (cut_ne_miss _ _)
      intro _ _
      apply bindReply_ne_miss (opt_ne_miss _ _)
      intro _ _
      apply bindReply_ne_miss (cut_ne_miss _ _)
      intro _ _
      apply bindReply_ne_miss (cut_ne_miss _ _)
      intro _ _
      apply bindReply_ne_miss (cut_ne_miss _ _)
      intros
      simp
    · intro e t
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rintro kw t k _ ht vt _ hkw ⟨hk, _, hpos⟩
    have hstart := (tok_bounds hkw).1.le
    have hkind : k.kind = .kwConst := tok_kind hkw
    simp only [hk, specSpan] at hstart
    simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
    have hi : t.ident src kw.stop ⦃ r out => NodePost (specSource src) t r out
        (eval (specSource src) call (.root (specMode t.mode)) kw.stop.val
          (Initial.ident (r := .variable_statement))) ⦄ := by
      apply WP.spec_mono (Parser.parser_ident_spec t src kw.stop vt h32 .variable_statement call)
      rintro ⟨_, _⟩ hp
      exact hp.toNode
    apply Post.bindCut kw.stop hi
    · intro e u
      cases e <;> simp [error.cut, cutError,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rintro key u n tr hu vu _ hit hn
    have hb := (eval_safe (run_safe grammar (specSource src) d.val)
      (Initial.ident (r := .variable_statement)) (.root (specMode t.mode)) kw.stop.val hpos n _ tr hit).bounds
    simp [error.cut, ← hu]
    apply Post.bind (types.optional_annotation_spec src u key.span.stop d vu hb.2 h32)
    · intro e v
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rintro ⟨stop, annot⟩ v opt _ hv vv a _ ⟨hlo, _, hopt⟩
    simp [← hv]
    apply Post.bindCut stop (Parser.parser_take_spec v src stop .Normal .Equal vv .variable_statement call)
    · intro e w
      cases e <;> simp [cutError,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rintro eq w _ _ hw vw b _ ⟨_, hgt, heq⟩
    simp [← hw]
    apply Post.bindCut eq.stop (expression.parse_expression_spec src w eq.stop d vw h32)
    · intro e y
      cases e <;> simp [cutError,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rintro value y x tr hy vy c hx hval
    have hstop := (run_safe grammar (specSource src) d.val .expression (.root (specMode w.mode))
      eq.stop.val heq x _ tr hx).bounds
    simp [← hy]
    apply Post.bindCut value.span.stop (Parser.parser_take_spec y src value.span.stop .Normal
      .Semicolon vy .variable_statement call)
    · intro e z
      cases e <;> simp [cutError,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rintro semi z se _ _ vz f _ ⟨hs, hlast, hhi⟩
    have hnv := hlo.trans (hgt.le.trans hstop.1)
    have hkv := hb.1.trans hnv
    have hdecl := hn.bounds.1.trans hnv
    have hlist := hstart.trans hkv
    have hstmt := hlist.trans hlast.le
    have hname := hn.2.grow (b := z.arena) (a.trans (b.trans (c.trans f)))
    have harg := resolve_option_grow hopt (b.trans (c.trans f))
    have hvalue := hval.2.grow (b := z.arena) f
    unfold Means at hname hvalue
    let decl := Node.mk ⟨key.span.start.val, value.span.stop.val⟩ (.variableDeclaration n opt x)
    simp [hk, hkind, hs, hn.1, hval.1, specSpan]
    apply Parser.parser_child (specSource src) _ _ _ decl h32 vz
    · simp [decodeNode, decodeKind, specSpan, decl, hdecl, hstop.2, hname, harg, hvalue]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro id p _ vp _ hnode
    simp
    step with parser.Delimited.single_spec (t := p) (specSource src) kw semi value.span.stop false
      hnode hkv hstop.2 as ⟨group, hg, hend⟩
    let list := Node.mk ⟨kw.start.val, value.span.stop.val⟩
      (.variableDeclarationList .kwConst ⟨⟨kw.stop.val, value.span.stop.val⟩, [decl], false⟩)
    apply Parser.parser_child (specSource src) _ _ _ list h32 vp
    · simp [decodeNode, decodeKind, specSpan, list, decl, hlist, hstop.2, hg.2, specTokenKind]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro gid q _ vq _ hgroup
    have hgs : group.span.start.val = kw.start.val := congrArg Span.start hg.1.symm
    unfold Means at hgroup
    simp
    rw [← hend]
    apply Parser.parser_node_body _ _ _ _ _ h32 vq
    simp [decodeNode, decodeKind, specSpan, hgs, hend, hstmt, hhi, hgroup, list, decl]

end seedbed_typescript.parser.«variable»
