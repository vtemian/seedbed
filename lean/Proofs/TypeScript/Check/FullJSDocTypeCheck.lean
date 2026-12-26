import Spec.TypeScript.Full.CheckJSDocRun
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Parser.FullCheckChoice
import Proofs.TypeScript.Parser.FullCheckComplete
import Proofs.TypeScript.Parser.FullRoleSearch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jsdoc_type_check

open Spec.TypeScript
open parser.full check_stack check_view source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

def Route.view : Route → Full.JSDocCheck.Route
  | .Docs => .docs
  | .Mark => .mark
  | .Dotted => .dotted
  | .Other => .other

private theorem route_spec (t : Tag) : route t ⦃ r => r.view = Full.JSDocCheck.route t.view ⦄ := by
  cases t <;> simp only [route, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem flag_val {s : Source} {v : Value} {b : Bool}
    (rel : DataRel s x v (.flag b)) : v = .Flag b := by
  cases rel
  rfl

private theorem mark_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n) {b : Bool}
    (pos : (Full.CheckView.fields n)[1]? = some ⟨"postfix", .flag b⟩) :
    mark x h info.span ⦃ r => AllHits r [Full.JSDocCheck.markIssue b n.span] ⦄ := by
  rw [mark]
  apply WP.spec_bind (field_spec (k := 1#usize) (c := ⟨"postfix", .flag b⟩) (all.fields node) pos)
  rintro _ ⟨slot, rfl, _, val⟩
  have eq := flag_val val
  cases b with
  | false =>
    simp only [eq]
    exact (WP.spec_ok _).mpr ⟨some (Full.JSDocCheck.markIssue false n.span),
      .some ⟨rfl, hdr.span, Full.JSDocCheck.pre_key⟩, rfl⟩
  | true =>
    simp only [eq]
    exact (WP.spec_ok _).mpr ⟨some (Full.JSDocCheck.markIssue true n.span),
      .some ⟨rfl, hdr.span, Full.JSDocCheck.post_key⟩, rfl⟩

private theorem dot_eq (k : token.TokenKind) : dot k = ok (specTokenKind k == .dot) := by
  cases k <;> rfl

private theorem scan_dot_spec (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (stop : Usize) :
    scan_dot src x stop ⦃ r => AllHits r (Full.JSDocCheck.scanDot env stop.val) ⦄ := by
  rw [scan_dot, SourceFile.kind, Std.bind_ok]
  apply WP.spec_bind (parser.full.file.mode_spec x.source_kind)
  intro mode hm
  apply WP.spec_bind (scanner.scan_correct src stop .Normal mode)
  intro result read
  simp only [specGoal] at read
  simp only [Full.JSDocCheck.scanDot, bytes, ← kind, hm, ← read]
  cases result with
  | Err => exact (WP.spec_ok _).mpr ⟨none, .none, rfl⟩
  | Ok item =>
    simp only [dot_eq, Std.bind_ok, specScan, specToken]
    cases specTokenKind item.kind == .dot with
    | false => exact (WP.spec_ok _).mpr ⟨none, .none, rfl⟩
    | true =>
      exact (WP.spec_ok _).mpr ⟨some (Full.JSDocCheck.dotIssue (specSpan item.span)),
        .some ⟨rfl, rfl, Full.JSDocCheck.dot_key⟩, rfl⟩

private theorem dotted_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (on : n.kind = .typeReference) {head : Full.Node} (first : n.atRole "typeName" = some head) :
    dotted src x h ⦃ r => AllHits r (if (n.itemsAt "typeArguments").isSome then
      Full.JSDocCheck.scanDot env head.span.stop else []) ⦄ := by
  rw [dotted]
  apply WP.spec_bind (group_spec (k := 1#usize) (role := "typeArguments") all node (by rw [on]; rfl))
  intro group rel
  generalize n.itemsAt "typeArguments" = args at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr ⟨none, .none, rfl⟩
  | some =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 17#usize) (role := "typeName") all node rfl)
    intro got seen
    rw [first] at seen
    cases seen with
    | @some info _ hdr =>
      rw [← hdr.span]
      exact scan_dot_spec env bytes kind info.span.stop

theorem check_jsdoc_type_check_ready (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (path : List Full.Ancestor) :
    check_jsdoc_type_check src x h info ⦃ r => AllHits r (Full.JSDocCheck.results env ⟨n, path⟩) ⦄ := by
  rw [check_jsdoc_type_check]
  apply WP.spec_bind (route_spec info.tag)
  intro res eq
  rw [hdr.tag] at eq
  cases res with
  | Other =>
    rw [Full.JSDocCheck.off env _ eq.symm]
    exact (WP.spec_ok _).mpr ⟨none, .none, rfl⟩
  | Docs =>
    rw [Full.JSDocCheck.document env _ eq.symm]
    exact (WP.spec_ok _).mpr ⟨some (Full.JSDocCheck.docIssue n.span),
      .some ⟨rfl, hdr.span, Full.JSDocCheck.doc_key⟩, rfl⟩
  | Mark =>
    obtain ⟨b, pos, answer⟩ := Full.JSDocCheck.operator env ⟨n, path⟩ eq.symm
    rw [answer]
    exact mark_spec all node hdr pos
  | Dotted =>
    obtain ⟨head, on, first, answer⟩ := Full.JSDocCheck.reference env ⟨n, path⟩ eq.symm
    rw [answer]
    exact dotted_spec all node env bytes kind on first

theorem check_jsdoc_type_check_spec {x : SourceFile} {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    {h : Handle} {n : Full.Node} (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : List Full.Ancestor) :
    check_jsdoc_type_check src x h info ⦃ r => AllHits r
      (Full.JSDocCheck.entries.filterMap (Full.SyntaxCheck.issue f.env ⟨n, path⟩)) ⦄ :=
  check_jsdoc_type_check_ready (complete_file valid) node hdr f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind) path

end seedbed_typescript.check.jsdoc_type_check
