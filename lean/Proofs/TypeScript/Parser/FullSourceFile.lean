import Proofs.TypeScript.Parser.FullHintItem
import Proofs.TypeScript.Parser.FullSourceAccess
import Proofs.TypeScript.Parser.FullSourcePublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full

open Spec.TypeScript

theorem file_hints.source_hints_spec (src : Slice U8) (pass : file.FirstPass) (d : Usize)
    {first : Full.FirstRows (specSource src) pass.kind.spec}
    (valid : pass.Valid (specSource src) first) (h32 : U32.max < Usize.max) :
    file_hints.source_hints src pass d ⦃ r =>
      file_hints.HintPost (specSource src) d.val (Full.sourceHints first) r ⦄ :=
  file_hints.source_hints_using file_hints.hints_spec src pass d valid h32

theorem source_file.parse_source_file_spec (src : Slice U8) (kind : file.FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    source_file.parse_source_file src kind depth ⦃ r =>
      source_file.SourcePost (specSource src) kind depth.val r ⦄ :=
  source_file.parse_source_file_using file_hints.hints_spec src kind depth h32

end seedbed_typescript.parser.full
