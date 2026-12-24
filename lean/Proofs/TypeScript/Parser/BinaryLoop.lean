import Proofs.TypeScript.Parser.BinaryNode
import Proofs.TypeScript.Parser.BinaryRest
import Proofs.TypeScript.Parser.Operand
import Proofs.TypeScript.Parser.Operator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

theorem chain_loop_spec (l : Level) (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : ExpressionGroup src depth) (n : Nat) (s : Parser) (left : Parsed) (x : Node)
    (h : s.log.Valid) (hx : NodeRel (specSource src) s left x)
    (hn : (specSource src).length - left.span.stop.val < n) :
    chain_loop l src s depth left ⦃ r out => NodeBodyPost (specSource src) s r out
      (restReply l (specSource src) (.root (specMode s.mode)) depth.val left.span.stop.val n x) ⦄ := by
  induction n generalizing s left x with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n more =>
    unfold chain_loop
    step with operator_spec src s left.span.stop depth l h h32 as ⟨r, t, hp⟩
    obtain ⟨hm, vt, ha, hl, hr⟩ := hp
    cases r with
    | Err e =>
      cases e with
      | Miss =>
        simp only [WP.spec_ok, rest_end x n hr.2]
        exact ⟨hm, vt, ha, hl, x, {}, rfl, hx.grow ha, by simp [hr.1 rfl]⟩
      | TooLarge =>
        simp
        exact ⟨hm, vt, ha, hl, hr⟩
      | Lexical _ | SyntaxError _ | Exhausted =>
        simp
        exact ⟨hm, vt, ha, hl, by rw [rest_end x n hr]⟩
    | Ok op =>
      obtain ⟨tok, tr, hop, ⟨hgt, htok⟩, ht⟩ := hr
      step with operand_spec src t op.span.stop depth l vt ih as ⟨r, u, hp⟩
      obtain ⟨hm', vu, ha', hl', hr⟩ := hp
      rw [hm] at hr
      have hsu := hm'.trans hm
      have hau := ha.trans ha'
      have hlu := hl.trans hl'
      cases r with
      | Err e =>
        cases e <;> simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
          refine ⟨hsu, vu, hau, hlu, ?_⟩
        case Miss => rw [rest_incomplete x n hop hr.2]; rfl
        case TooLarge => exact hr
        all_goals rw [rest_incomplete x n hop hr]; rfl
      | Ok right =>
        obtain ⟨y, rest, hy, hv, ht'⟩ := hr
        have bounds := operand_bounds htok.bounds.2 hy
        have hlt : left.span.stop.val < right.span.stop.val := Nat.lt_of_lt_of_le hgt bounds.1
        have hn' : (specSource src).length - right.span.stop.val < n := by scalar_tac
        have hd := binary_node (l := l) (hx.grow (t := u) hau) (htok.grow ha') hv hlt
        rw [rest_next x n hop hy hlt]
        simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch]
        apply WP.spec_mono (P₀ := fun p => NodeBodyPost (specSource src) u p.1 p.2
          (restReply l (specSource src) (.root (specMode s.mode)) depth.val right.span.stop.val n
            (binaryNode l x (tok, y))))
        · apply Parser.parser_child _ _ _ _ _ h32 vu hd
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          intro id w hw vw _ hnode
          rw [← hsu, ← hw]
          simp
          exact more w ⟨id, {left.span with stop := right.span.stop}⟩ _ vw
            ⟨(decodeNode_span hd).1, hnode⟩ hn'
        · rintro ⟨r, out⟩ hp
          apply Post.prepend hp hsu hau hlu
          simp [ht', ht, Derivation.append]

end seedbed_typescript.parser.binary
