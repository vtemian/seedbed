import Spec.PHP.Full.Projection
import Spec.PHP.Initial

namespace Spec.PHP.Full

def external : Initial.Kind → Nat
  | .html => 267
  | .openTag => 394
  | .echoTag => 395
  | .closeTag => 396
  | .whitespace => 397
  | .echo => 291
  | .integer => 260
  | .plus => 43
  | .star => 42
  | .semicolon => 59
  | .eof => 0

def projectInitial (t : Initial.Token) : Option Terminal :=
  project (external t.kind) t.start t.stop

private def internal : Initial.Kind → Nat
  | .html => 28
  | .openTag => 155
  | .echoTag => 156
  | .closeTag => 157
  | .whitespace => 158
  | .echo => 52
  | .integer => 21
  | .plus => 12
  | .star => 14
  | .semicolon => 176
  | .eof => 0

theorem initial_symbols (k : Initial.Kind) :
    grammar.terminal (external k) = some (internal k) := by
  cases k <;> decide +kernel

private def convert (t : Initial.Token) : Terminal :=
  ⟨internal t.kind, t.start, t.stop⟩

theorem project_initial (ts : List Initial.Token) :
    ts.filterMap projectInitial = (ts.filterMap Initial.terminal).map convert := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have one : projectInitial t = (Initial.terminal t).map convert := by
      have raw : projectInitial t = (Initial.terminal t).map fun u =>
          Terminal.mk ((grammar.terminal (external u.kind)).getD 2) u.start u.stop := by
        obtain ⟨k, a, b⟩ := t
        cases k <;> rfl
      unfold convert
      simpa only [initial_symbols, Option.getD_some] using raw
    rw [List.filterMap_cons, List.filterMap_cons, one, ih]
    cases Initial.terminal t <;> rfl

private def number (pos : Nat) : Tree :=
  .node 487 [.node 535 [.leaf ⟨21, pos, pos + 1⟩]]

private def product : Initial.Product → Tree
  | .number i => number i
  | .times p op i => .node 450 [product p, .leaf ⟨14, op, op + 1⟩, number i]

private def expression : Initial.Expression → Tree
  | .term p => product p
  | .add e op p => .node 448 [expression e, .leaf ⟨12, op, op + 1⟩, product p]

private def statement : Initial.Statement → Tree
  | .html i j => .node 163 [.leaf ⟨28, i, j⟩]
  | .empty i j => .node 170 [.leaf ⟨176, i, j⟩]
  | .echo i j e a b =>
    .node 162 [.leaf ⟨52, i, j⟩, .node 397 [.node 398 [expression e]], .leaf ⟨176, a, b⟩]

private def append (prev : Tree) (s : Initial.Statement) : Tree :=
  .node 85 [prev, .node 111 [statement s]]

def embed (ss : List Initial.Statement) (stop : Nat) : Tree :=
  .node 0 [.node 1 [ss.foldl append (.node 86 [])], .leaf ⟨0, stop, stop⟩]

theorem unary (n lhs : Nat) {s : Nat} {t : Tree} {input : List Terminal}
    (child : Derives grammar s t input) (rule : grammar.rule n = some ⟨lhs, [s], none⟩) :
    Derives grammar lhs (.node n [t]) input := by
  have h := Derives.node rule (.cons child .nil)
  simpa only [List.append_nil] using h

private theorem leaf (n start stop : Nat) (lt : n < firstNonterminal) :
    Derives grammar n (.leaf ⟨n, start, stop⟩) [⟨n, start, stop⟩] :=
  .leaf ⟨n, start, stop⟩ lt

private theorem literal (i : Nat) :
    Derives grammar 331 (number i) [⟨21, i, i + 1⟩] :=
  unary 487 331 (unary 535 349 (leaf 21 i (i + 1) (by decide)) rfl) rfl

private theorem product_derives (p : Initial.Product) :
    Derives grammar 331 (product p) (p.tokens.map convert) := by
  induction p with
  | number i => exact literal i
  | times p op i ih =>
    rw [Initial.Product.tokens, List.map_append]
    have star := leaf 14 op (op + 1) (by decide)
    exact .node (p := ⟨331, [331, 14, 331], none⟩) rfl (.cons ih (.cons star (.cons (literal i) .nil)))

private theorem expression_derives (e : Initial.Expression) :
    Derives grammar 331 (expression e) (e.tokens.map convert) := by
  induction e with
  | term p => exact product_derives p
  | add e op p ih =>
    have plus := leaf 12 op (op + 1) (by decide)
    have tail := Forest.cons (product_derives p) Forest.nil
    rw [List.append_nil] at tail
    rw [Initial.Expression.tokens, List.append_assoc, List.map_append, List.map_append]
    exact .node (p := ⟨331, [331, 12, 331], none⟩) rfl (.cons ih (.cons plus tail))

private theorem statement_derives (s : Initial.Statement) :
    Derives grammar 218 (statement s) (s.tokens.map convert) := by
  cases s with
  | html i j => exact unary 163 218 (leaf 28 i j (by decide)) rfl
  | empty i j => exact unary 170 218 (leaf 176 i j (by decide)) rfl
  | echo i j e a b =>
    have start := leaf 52 i j (by decide)
    have exprs := unary 397 322 (unary 398 323 (expression_derives e) rfl) rfl
    have stop := leaf 176 a b (by decide)
    rw [Initial.Statement.tokens, List.map_cons, List.map_append]
    exact .node (p := ⟨218, [52, 322, 176], none⟩) rfl (.cons start (.cons exprs (.cons stop .nil)))

private theorem statements (ss : List Initial.Statement) {acc : Tree} {ts : List Terminal}
    (d : Derives grammar 191 acc ts) :
    Derives grammar 191 (ss.foldl append acc) (ts ++ (ss.flatMap Initial.Statement.tokens).map convert) := by
  induction ss generalizing acc ts with
  | nil => simpa using d
  | cons s ss ih =>
    have next := Forest.cons (unary 111 202 (statement_derives s) rfl) Forest.nil
    rw [List.append_nil] at next
    have step : Derives grammar 191 (append acc s) (ts ++ s.tokens.map convert) :=
      .node (p := ⟨191, [191, 202], none⟩) rfl (.cons d next)
    simpa only [List.flatMap_cons, List.map_append, List.foldl_cons, List.append_assoc] using ih step

theorem embed_derives {src : Source} {ss : List Initial.Statement} (d : Initial.derives src ss) :
    ∃ ts, Initial.scan src 0 false = some ts ∧
      Derives grammar 185 (embed ss src.length) (ts.filterMap projectInitial) := by
  obtain ⟨ts, scanned, tokens⟩ := Option.map_eq_some_iff.mp d
  refine ⟨ts, scanned, ?_⟩
  rw [project_initial, tokens, List.map_append]
  have empty : Derives grammar 191 (.node 86 []) [] :=
    .node (p := ⟨191, [], none⟩) rfl .nil
  have start := unary 1 186 (statements ss empty) rfl
  have eof := leaf 0 src.length src.length (by decide)
  exact .node (p := ⟨185, [186, 0], none⟩) rfl (.cons start (.cons eof .nil))

end Spec.PHP.Full
