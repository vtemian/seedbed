import Proofs.TypeScript.JavaScript.Driver
import Proofs.TypeScript.JavaScript.FileKind
import Proofs.TypeScript.Parser.FullCheckHandle
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.JavaScript.File
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript.source

open Spec.TypeScript

abbrev Output := core.result.Result SourceFile dispatch.StageError

def storageKind : token.Mode → file.FileKind
  | .Ts => .Ts
  | .Tsx => .Tsx

private theorem storage_eq (range : text.Span) (list : Items) (eof : text.Span) (s : Parser) :
    source_file.javascript_tree range list eof s =
      ok ⟨storageKind s.mode, range, list, eof, ⟨false, false⟩, none, .Script, none, false, s⟩ := by
  obtain ⟨mode, _, _⟩ := s
  cases mode <;>
    simp only [source_file.javascript_tree, storageKind, file_hints.empty_eq, Std.bind_ok] <;> rfl

structure SourceFile.Valid (src : Source) (kind : FileKind) (base : SourceType) (x : SourceFile)
    (f : JavaScript.File) (tr : Initial.Derivation) : Prop where
  fileKind : x.source_kind = kind
  sourceType : x.goal.spec = kind.spec.sourceType base.spec
  mode : specMode x.storage.parser.mode = kind.spec.scannerMode
  schema : x.storage.source_kind = storageKind x.storage.parser.mode
  hints : x.storage.hints.view = {}
  span : specSpan x.storage.range = ⟨0, src.length⟩
  statements : resolveItems src (decode src x.storage.parser.nodes.val) x.storage.list = some f.1
  eof : specSpan x.storage.last = f.2.span
  log : x.storage.parser.log.Valid
  tokens : x.storage.parser.log.tokens.map specToken = tr.tokens

def SourceFile.tree (src : Source) (x : SourceFile) : Option Full.Node :=
  x.storage.tree src

theorem SourceFile.Valid.tree {src : Source} {kind : FileKind} {base : SourceType}
    {x : SourceFile} {f : JavaScript.File} {tr : Initial.Derivation} (h : x.Valid src kind base f tr) :
    x.tree src = some (JavaScript.tree src f) := by
  rw [SourceFile.tree, source_file.SourceFile.tree, h.statements, Option.map_some,
    h.span, h.schema, h.hints, h.eof]
  cases x.storage.parser.mode <;> rfl

theorem SourceFile.Valid.root {src : Source} {kind : FileKind} {base : SourceType}
    {x : SourceFile} {f : JavaScript.File} {tr : Initial.Derivation} (h : x.Valid src kind base f tr) :
    (check_view.projection src x.storage).node .Source (JavaScript.tree src f) :=
  ⟨.source h.tree, .root h.tree⟩

def Probed (src : Slice U8) (kind : FileKind) (base : SourceType) (depth : Usize)
    (r : driver.Reply) (out : Parser) : Prop :=
  validateUtf8 (specSource src) 0 = none ∧ out.log.Valid ∧
    ∃ goal mode s, kind.source_type base = ok goal ∧ kind.scanner_mode = ok mode ∧
      Parser.empty mode = ok s ∧
      probe_incremental src s ⟨0#usize, depth, project (JavaScript.context kind.spec goal.spec)⟩
        (.Items .File) goal = ok (r, out)

def SourcePost (src : Slice U8) (kind : FileKind) (base : SourceType) (depth : Usize) :
    Output → Prop
  | .Ok x => ∃ f tr, JavaScript.parse (specSource src) kind.spec base.spec depth.val =
      .hit f (specSource src).length tr ∧ x.Valid (specSource src) kind base f tr
  | .Err (.Parse .TooLarge) =>
    ∃ r out, Probed src kind base depth r out ∧
      ((r = .Err (.Parse .TooLarge) ∧
        (U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length)) ∨
       (∃ list, r = .Ok (.Items list) ∧ out.log.live.val = Usize.max))
  | .Err (.Parse .Exhausted) =>
    JavaScript.parse (specSource src) kind.spec base.spec depth.val = .fail .exhausted
  | .Err (.Parse (.Lexical e)) =>
    JavaScript.parse (specSource src) kind.spec base.spec depth.val = .fail (.lexical (specLexError e))
  | .Err (.Parse (.SyntaxError p)) =>
    JavaScript.parse (specSource src) kind.spec base.spec depth.val = .fail (.syntaxError p.val)
  | .Err (.Parse .Miss) | .Err (.Pending _) => False

private theorem finish_spec (src : Slice U8) (kind : FileKind) (base goal : SourceType)
    (depth : Usize) (list : Items) (s : Parser) {items : Initial.Items Full.Node}
    {tr : Initial.Derivation} (hg : goal.spec = kind.spec.sourceType base.spec)
    (mode : specMode s.mode = kind.spec.scannerMode)
    (ran : Probed src kind base depth (.Ok (.Items list)) s)
    (read : Initial.run (JavaScript.grammar (.javascript goal.spec)) (specSource src)
      depth.val .file (JavaScript.context kind.spec goal.spec) 0 = .hit items list.span.stop.val tr)
    (rel : resolveItems (specSource src) (decode (specSource src) s.nodes.val) list = some items)
    (seen : s.log.tokens.map specToken = tr.tokens) :
    finish src kind goal list s ⦃ r => SourcePost src kind base depth r ⦄ := by
  rw [finish]
  apply WP.spec_bind (scanner.scan_correct src list.span.stop .Normal s.mode)
  intro head scan
  simp only [specGoal, mode] at scan
  cases head with
  | Err err =>
    rw [WP.spec_ok, SourcePost, JavaScript.parse, ran.1, ← hg, Initial.runFile, read]
    simp only [JavaScript.context, ← scan]
    rfl
  | Ok word =>
    have peek : Initial.scan (specSource src) list.span.stop.val .normal kind.spec.scannerMode =
        .ok (specToken word) := scan.symm
    simp only [kind_ne, Std.bind_ok, show specTokenKind word.kind = (specToken word).kind by rfl,
      show specTokenKind .Eof = .eof by rfl]
    by_cases last : (specToken word).kind = .eof
    · simp only [ite_eq_left last, Bool.false_eq_true, ↓reduceIte]
      step with trace.Trace.trace_push_spec s.log word ran.2.1 as ⟨r, log, push⟩
      rcases push with ⟨rfl, rfl, large⟩ | ⟨rfl, valid, _, tokens⟩
      · erw [WP.spec_ok]
        exact ⟨_, s, ran, .inr ⟨list, rfl, large⟩⟩
      have hit : JavaScript.parse (specSource src) kind.spec base.spec depth.val =
          .hit (items, specToken word) (specToken word).span.stop
            { tr with tokens := tr.tokens ++ [specToken word] } := by
        rw [JavaScript.parse, ran.1, ← hg, Initial.runFile, read]
        simp only [JavaScript.context, peek, last, ↓reduceIte]
      rw [(JavaScript.parse_replay hit).2.1] at hit
      erw [storage_eq, Std.bind_ok, WP.spec_ok]
      refine ⟨_, _, hit, rfl, hg, mode, rfl, rfl, ?_, rel, rfl, valid, ?_⟩
      · simp [specSpan, specSource]
      · change log.tokens.map specToken = tr.tokens ++ [specToken word]
        rw [tokens, List.map_append, seen, List.map_singleton]
    · simp only [ite_eq_right last, ↓reduceIte]
      rw [WP.spec_ok, SourcePost, JavaScript.parse, ran.1, ← hg, Initial.runFile, read]
      simp only [JavaScript.context, peek, ite_eq_right last]
      rfl

theorem javascript_parse_source_file_spec (src : Slice U8) (kind : FileKind)
    (base : SourceType) (depth : Usize) (h32 : U32.max < Usize.max) :
    parse_source_file src kind base depth ⦃ r => SourcePost src kind base depth r ⦄ := by
  rw [parse_source_file]
  apply WP.spec_bind (scanner.utf8.validate_utf8_spec src 0#usize)
  intro r valid
  cases r with
  | Err err =>
    have bad : validateUtf8 (specSource src) 0 = some (specLexError err) := valid.symm
    rw [WP.spec_ok, SourcePost, JavaScript.parse, bad]
  | Ok _ =>
    have utf8 : validateUtf8 (specSource src) 0 = none := valid.symm
    obtain ⟨goal, hg, chosen⟩ := parser.file.result_of_spec (javascript_source_type_spec kind base)
    obtain ⟨mode, hm, scannerMode⟩ := parser.file.result_of_spec (javascript_scanner_mode_spec kind)
    obtain ⟨s, hs, sm, log, _, empty, _⟩ := parser.file.result_of_spec (Parser.empty_spec mode)
    let ctx := JavaScript.context kind.spec goal.spec
    let q : Request := ⟨0#usize, depth, project ctx⟩
    have modeEq : ctx.mode = specMode s.mode := by rw [sm, scannerMode]; rfl
    obtain ⟨⟨answer, out⟩, eq, post⟩ := parser.file.result_of_spec
      (javascript_probe_spec src s q (.Items .File) goal ctx modeEq rfl log h32)
    have run : Probed src kind base depth answer out :=
      ⟨utf8, post.stage.1.2.1, goal, mode, s, hg, hm, hs, eq⟩
    change dispatch.CompletePost (dispatch.ItemsValue (specSource src)) s answer out
      (Initial.run (JavaScript.grammar (.javascript goal.spec)) (specSource src)
        depth.val .file ctx 0) at post
    obtain ⟨result, rfl, ext, facts⟩ := post
    simp only [hg, hm, hs, Context.root, Std.bind_ok]
    cases goal <;> simp only [Std.bind_ok] <;> erw [eq, Std.bind_ok]
    all_goals
      cases result with
      | Err e =>
        cases e <;> simp only [FailurePost] at facts
        case TooLarge =>
          erw [WP.spec_ok]
          exact ⟨_, out, run, .inl ⟨rfl, facts⟩⟩
        case Miss =>
          erw [WP.spec_ok, SourcePost, JavaScript.parse, utf8, ← chosen, Initial.runFile, facts.2]
          rfl
        all_goals
          erw [WP.spec_ok, SourcePost, JavaScript.parse, utf8, ← chosen, Initial.runFile, facts]
      | Ok x =>
        obtain ⟨items, stop, tr, read, ⟨list, rfl, rel⟩, seen⟩ := facts
        rw [rel.1] at read
        have tokens := trace.Trace.tokens_of_seen (s := s.log) (t := out.log) (tr := tr) seen
        rw [empty, List.map_nil, List.nil_append] at tokens
        exact finish_spec src kind base _ depth list out chosen
          (by rw [ext.1, sm, scannerMode]) run read rel.2 tokens

def FileView (src : Source) (kind : FileKind) (base : SourceType) (x : SourceFile)
    (f : JavaScript.File) (tr : Initial.Derivation) : Prop :=
  x.kind = ok kind ∧ (x.source_type ⦃ g => g.spec = kind.spec.sourceType base.spec ⦄) ∧
  (x.span ⦃ s => specSpan s = ⟨0, src.length⟩ ⦄) ∧ (x.eof ⦃ s => specSpan s = f.2.span ⦄) ∧
  (x.state ⦃ s => s = x.storage.parser ∧ specMode s.mode = kind.spec.scannerMode ⦄) ∧
  x.tree src = some (JavaScript.tree src f) ∧
  (check_view.projection src x.storage).node .Source (JavaScript.tree src f) ∧
  (x.statements ⦃ list => resolveItems src (decode src x.storage.parser.nodes.val) list = some f.1 ⦄) ∧
  (∀ i : NodeId, x.node i ⦃ n => n = x.storage.parser.nodes.val[i.val]? ⦄) ∧
  (x.trace ⦃ log => log.Valid ∧ log.tokens.map specToken = tr.tokens ∧
    Initial.replay src 0 ((log.tokens.map specToken).map Token.goal) kind.spec.scannerMode =
      some (log.tokens.map specToken) ∧
    Spec.TypeScript.rebuild src (log.tokens.map specToken) = src ⦄)

theorem javascript_file_view_spec (src : Slice U8) (kind : FileKind) (base : SourceType)
    (depth : Usize) (h32 : U32.max < Usize.max) (x : SourceFile)
    (okFile : parse_source_file src kind base depth = ok (.Ok x)) :
    ∃ f tr, JavaScript.parseFile (specSource src) kind.spec base.spec =
      .hit f (specSource src).length tr ∧ FileView (specSource src) kind base x f tr := by
  have post := javascript_parse_source_file_spec src kind base depth h32
  rw [okFile, WP.spec_ok, SourcePost] at post
  obtain ⟨f, tr, hit, h⟩ := post
  have same := (JavaScript.parse_outcome (specSource src) kind.spec base.spec depth.val).resolve_left
    (by simp [hit])
  refine ⟨f, tr, same.symm.trans hit, congrArg ok h.fileKind, (WP.spec_ok _).mpr h.sourceType,
    (WP.spec_ok _).mpr h.span, (WP.spec_ok _).mpr h.eof, (WP.spec_ok _).mpr ⟨rfl, h.mode⟩,
    h.tree, h.root, (WP.spec_ok _).mpr h.statements,
    Parser.node_spec x.storage.parser, (WP.spec_ok _).mpr ⟨h.log, h.tokens, ?_⟩⟩
  rw [h.tokens]
  exact (JavaScript.parse_replay hit).2.2.2

theorem javascript_sufficient_depth_spec (src : Slice U8) (kind : FileKind) (base : SourceType)
    (h32 : U32.max < Usize.max) (depth : Usize)
    (enough : driver.memory.sufficient_depth (Slice.len src) = ok (some depth)) :
    parse_source_file src kind base depth ⦃ r => r ≠ .Err (.Parse .Exhausted) ⦄ := by
  have room := driver.memory.sufficient_depth_spec src
  rw [enough, WP.spec_ok] at room
  have room := room depth rfl
  apply WP.spec_mono (javascript_parse_source_file_spec src kind base depth h32)
  intro r post eq
  subst r
  rw [SourcePost] at post
  have done := JavaScript.fuel_enough (specSource src) kind.spec base.spec depth.val
    (by rw [← room, Nat.two_mul]; exact Nat.le_add_left _ _)
  rw [post] at done
  exact done

end seedbed_typescript.parser.full.javascript.source
