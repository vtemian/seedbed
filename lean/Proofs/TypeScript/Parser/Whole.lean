import Proofs.TypeScript.Lexical.Validate
import Proofs.TypeScript.Parser.EndOfFile
import Proofs.TypeScript.Parser.File
import Proofs.TypeScript.Parser.KeywordEscape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

theorem run_file_spec (src : Slice U8) (s : Parser) (depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    run_file src s depth ⦃ r out => NodePost (specSource src) s r out
      (Initial.parse (specSource src) (specMode s.mode) depth.val) ⦄ := by
  apply WP.spec_mono (P₀ := fun p => NodeBodyPost (specSource src) s p.1 p.2
    (Initial.parse (specSource src) (specMode s.mode) depth.val))
  swap
  · rintro ⟨r, out⟩ hp
    apply Post.close hp
    rintro rfl
    exact parse_ne_miss _ _ _ hp.2.2.2.2.2
  rw [parse_eq]
  unfold run_file
  step as ⟨validation, hv⟩
  change scanner.utf8.specValidation validation = validateUtf8 (specSource src) 0 at hv
  rw [← hv]
  cases validation
  case Err => simp [scanner.utf8.specValidation, NodeBodyPost, Post, h]
  simp only [scanner.utf8.specValidation]
  apply Post.bindCut 0#usize (parse_file_spec src s 0#usize depth h h32)
  · intro e t
    cases e <;> simp [error.cut, cutError, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro items t xs _ ht vt _ _ hitems
  simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (end_of_file_spec src t items.span.stop vt h32)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro eof u last _ _ vu ha _ heof
  have hlist := ItemsRel.grow (t := u) hitems ha
  have hend := heof.2
  unfold Means at hend
  unfold ItemsRel at hlist
  simp
  let file := Node.mk ⟨0, eof.span.stop.val⟩ (.sourceFile xs last)
  apply Parser.parser_child (specSource src) _ _ _ file h32 vu
  · simp [decodeNode, decodeKind, specSpan, hlist, hend, heof.bounds.2, file]
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  intro id w _ vw _ hfile
  simp
  step with keyword.first_keyword_escape_spec src hfile as ⟨pos, hp⟩
  cases pos <;> simp [Post, finishFile, ← hp, NodeRel, specSpan, Node.span, vw, hfile, file]

end seedbed_typescript.parser.file
