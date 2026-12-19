import Spec.TypeScript.Rules.Expressions
import Spec.TypeScript.EvalDepth
import Spec.TypeScript.EvalTrace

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

private def elements : Body .file (Items Node) :=
  .tag ⟨"elements", by decide⟩
    (.map (fun (start, statements, stop) => ⟨⟨start, stop⟩, statements, false⟩)
      (.here ⋄ .many (.ref .statement) ⋄ .here))

def grammar : Grammar Value
  | .file => some elements
  | .statement => some (.choice (.tag ⟨"variable", by decide⟩ (.ref .variable_statement))
      (.choice conditional expressionStatement))
  | .variable_statement => some variableStatement
  | r => expressionGrammar r

def parse (src : Source) (mode : Mode) (depth : Nat) : Reply Node :=
  match runFile grammar src ⟨mode⟩ depth with
  | .fail reason => .fail reason
  | .hit (statements, eof) next trace =>
    let file := Node.mk ⟨0, next⟩ (.sourceFile statements (.mk eof.span .endOfFileToken))
    .hit file next trace

variable {src : Source} {mode : Mode} {depth : Nat} {tree : Node} {next : Nat} {trace : Derivation}

theorem parse_trace (h : parse src mode depth = .hit tree next trace) :
    next = src.length ∧ tree.span = ⟨0, src.length⟩ ∧
    replay src 0 (trace.tokens.map Token.goal) mode = some trace.tokens := by
  rw [parse] at h
  split at h
  · contradiction
  next statements eof stop logged hr =>
    obtain ⟨he, _, ht⟩ := runFile_replay hr
    cases h
    exact ⟨he, congrArg (Span.mk 0) he, ht⟩

theorem parse_rebuild (h : parse src mode depth = .hit tree next trace) :
    Spec.TypeScript.rebuild src trace.tokens = src :=
  replay_rebuild (parse_trace h).2.2

theorem parse_mono {more : Nat} (hd : depth ≤ more) (h : parse src mode depth ≠ .fail .exhausted) :
    parse src mode more = parse src mode depth := by
  have hn : runFile grammar src ⟨mode⟩ depth ≠ .fail .exhausted := by
    intro he
    exact h (by rw [parse, he])
  rw [parse, parse, runFile_mono hd hn]

end Spec.TypeScript.Initial
