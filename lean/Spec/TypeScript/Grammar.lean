import Spec.TypeScript.Rules.Expressions
import Spec.TypeScript.EvalDepth
import Spec.TypeScript.EvalTrace
import Spec.TypeScript.KeywordEscape
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript.Initial

private def variableStatement : Body .variable_statement Node :=
  .tag ⟨"const", by decide⟩
    (.map (fun (kw, name, annotation, _, value, semi) =>
      let decl := Node.mk ⟨name.span.start, value.span.stop⟩ (.variableDeclaration name annotation value)
      let decls := Items.mk ⟨kw.span.stop, value.span.stop⟩ [decl] false
      let group := Node.mk ⟨kw.span.start, value.span.stop⟩ (.variableDeclarationList kw.kind decls)
      .mk ⟨kw.span.start, semi.span.stop⟩ (.variableStatement group))
      (tok .kwConst ⋄ .cut ident ⋄ opt (.ref .annotation) ⋄ .cut (tok .equal) ⋄
       .cut (.ref .expression) ⋄ .cut (tok .semicolon)))

private def conditional : Body .statement Node :=
  .tag ⟨"if", by decide⟩
    (.map (fun (kw, _, condition, _, body) =>
      .mk ⟨kw.span.start, body.span.stop⟩ (.ifStatement condition body none))
      (tok .kwIf ⋄ .cut (tok .leftParen) ⋄ .cut (.ref .expression) ⋄
       .cut (tok .rightParen) ⋄ .cut (.ref .statement)))

private def expressionStatement : Body .statement Node :=
  .tag ⟨"expression", by decide⟩
    (.map (fun (value, semi) =>
      .mk ⟨value.span.start, semi.span.stop⟩ (.expressionStatement value))
      (.ref .expression ⋄ .cut (tok .semicolon)))

private def elements : Grammar.body Value .file :=
  action ⟨"elements", by decide⟩
    (fun (start, statements, stop) => ⟨⟨start, stop⟩, statements, false⟩)
    (.here ⋄ .many (.ref .statement) ⋄ .here)

def grammar : Grammar Value
  | .file => some elements
  | .statement => some (.choice (.tag ⟨"variable", by decide⟩ (.ref .variable_statement))
      (.choice conditional expressionStatement))
  | .variable_statement => some variableStatement
  | r => expressionGrammar r

def finishFile (src : Source) (file : Node) (stop : Nat) (trace : Derivation) : Reply Node :=
  match firstKeywordEscape src file with
  | some pos => .fail (.syntaxError pos)
  | none => .hit file stop trace

def parse (src : Source) (mode : Mode) (depth : Nat) : Reply Node :=
  match validateUtf8 src 0 with
  | some d => .fail (.lexical d)
  | none =>
    match runFile grammar src (.root mode) depth with
    | .fail reason => .fail reason
    | .hit (statements, eof) next trace =>
      let file := Node.mk ⟨0, next⟩ (.sourceFile statements (.mk eof.span .endOfFileToken))
      finishFile src file next trace

variable {src : Source} {mode : Mode} {depth : Nat} {tree : Node} {next : Nat} {trace : Derivation}

private theorem parse_success (h : parse src mode depth = .hit tree next trace) :
    firstKeywordEscape src tree = none ∧ next = src.length ∧ tree.span = ⟨0, src.length⟩ ∧
    replay src 0 (trace.tokens.map Token.goal) mode = some trace.tokens := by
  rw [parse] at h
  split at h
  · contradiction
  split at h
  · contradiction
  next statements eof stop logged hr =>
    obtain ⟨he, _, ht⟩ := runFile_replay hr
    simp only [finishFile] at h
    split at h
    · contradiction
    next hk =>
      cases h
      exact ⟨hk, he, congrArg (Span.mk 0) he, ht⟩

theorem parse_no_keyword_escape (h : parse src mode depth = .hit tree next trace) :
    firstKeywordEscape src tree = none :=
  (parse_success h).1

theorem parse_trace (h : parse src mode depth = .hit tree next trace) :
    next = src.length ∧ tree.span = ⟨0, src.length⟩ ∧
    replay src 0 (trace.tokens.map Token.goal) mode = some trace.tokens :=
  (parse_success h).2

theorem parse_rebuild (h : parse src mode depth = .hit tree next trace) :
    Spec.TypeScript.rebuild src trace.tokens = src :=
  replay_rebuild (parse_trace h).2.2

theorem parse_mono {more : Nat} (hd : depth ≤ more) (h : parse src mode depth ≠ .fail .exhausted) :
    parse src mode more = parse src mode depth := by
  cases hv : validateUtf8 src 0 with
  | some => simp [parse, hv]
  | none =>
    have hn : runFile grammar src (.root mode) depth ≠ .fail .exhausted := by
      intro he
      exact h (by simp only [parse, hv, he])
    simp only [parse, hv, runFile_mono hd hn]

end Spec.TypeScript.Initial
