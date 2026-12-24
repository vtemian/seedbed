import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadImportClauseRun
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StaticImportRun

namespace Spec.TypeScript.Full

open Initial

def equalsMarker (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind == .kwFrom || t.kind == .comma then .fail .miss
    else if t.kind = .equal then .hit t t.span.stop {tokens := [t]}
    else .fail (.syntaxError t.span.start)

def importEqualsNode (ctx : Context) (start : Nat) (typed : Bool)
    (key target : Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .importEqualsDeclaration
    (.optionalMany none (.child key (.flag typed (.child target .nil))))

def equalsOperand (src : Read.Input) (ctx : Context) (start d : Nat) (typed : Bool)
    (key : Node) (a : Reply Node) : Reply Node :=
  bindReply a fun target p => moduleFinish src ctx p d (importEqualsNode ctx start typed key target)

def equalsName (src : Read.Input) (ctx : Context) (start pos d : Nat) (typed : Bool)
    (call : Call Value) : Reply Node :=
  bindReply (Read.run grammar src d .identifier_reference ctx pos) fun key p =>
    bindReply (equalsMarker src ctx p) fun _ q =>
      equalsOperand src ctx start d typed key (call .module_reference ctx q)

def equalsBranch (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kw first : Token) (p : Nat) (tr : Derivation) : Reply Node :=
  match Read.selectImportPhase src ctx first with
  | .ordinary =>
    markReply .import_equals_declaration "ordinary" pos
      (prependReply tr (equalsName src ctx kw.span.start p d false call))
  | .typeOnly =>
    markReply .import_equals_declaration "type" pos
      (prependReply (tr.append {tokens := [first]})
        (equalsName src ctx kw.span.start first.span.stop d true call))
  | .deferred => .fail .miss

def importEqualsReply (src : Read.Input) (ctx : Context) (pos d : Nat)
    (call : Call Value) : Reply Node :=
  match staticImportReply src ctx pos with
  | .fail why => .fail why
  | .hit (kw, first) p tr => equalsBranch src ctx pos d call kw first p tr

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {extra : Rule → Bool} {r : Rule}

private def followsImport {r : Rule} : Body r Unit :=
  .negative (.choice (tok .kwFrom) (tok .comma))

private theorem eval_equalsMarker :
    bindReply (Doc.eval (owner := r) src.entry src.bytes call ctx pos followsImport)
      (fun _ q => typeCloseRequired src ctx q .equal) = equalsMarker src ctx pos := by
  rw [followsImport, Doc.eval_negative, Doc.eval_choice, eval_importToken (src := src) (by decide),
    eval_importToken (src := src) (by decide), importToken, importToken, equalsMarker]
  cases h : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [negativeReply, choiceReply, bindReply_pure, typeCloseRequired, h]
  | ok t =>
    by_cases hf : t.kind = .kwFrom
    · simp [hf, negativeReply, choiceReply, bindReply]
    by_cases hc : t.kind = .comma <;>
      simp [hf, hc, negativeReply, choiceReply, bindReply, typeCloseRequired, h, Derivation.append]
    by_cases he : t.kind = .equal <;> simp [he]

private theorem eval_equalsPart (label : Alternative .import_equals_declaration) (typed : Bool)
    (active : enabled _ label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (importEqualsPart label typed) =
      markReply .import_equals_declaration label.val pos
        (bindReply (staticImportReply src ctx pos) fun pair p =>
          bindReply (Doc.eval (owner := .import_equals_declaration) src.entry src.bytes (Read.run (incremental extra) src d)
            ctx p (importPhase (if typed then .typeOnly else .ordinary))) fun _ q =>
              equalsName src ctx pair.1.span.start q d typed (Read.run (incremental extra) src d)) := by
  have same : Read.run (incremental extra) src d .identifier_reference =
      Read.run grammar src d .identifier_reference := Read.incremental_available (r := .identifier_reference) rfl
  have marker (q : Nat) := eval_equalsMarker (src := src) (ctx := ctx) (pos := q)
    (r := .import_equals_declaration) (call := Read.run (incremental extra) src d)
  unfold followsImport at marker
  simp only [importEqualsPart, Doc.eval_tag, ite_eq_left active, Doc.eval_importMap, Doc.eval_map, Doc.eval_seq,
    eval_staticImport (src := src), Doc.eval_ref, same, eval_importRequired (src := src) (k := .equal) (by decide),
    eval_incremental_checkedStop (src := src), equalsName, equalsOperand, moduleFinish, importEqualsNode,
    ← marker, bindReply_assoc, bindReply_pure]

theorem run_incremental_import_equals_declaration (d : Nat)
    (on : extra .import_equals_declaration = true) :
    Read.run (incremental extra) src (d + 1) .import_equals_declaration ctx pos =
      importEqualsReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := importEqualsDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos importEqualsDeclaration = _
  rw [importEqualsDeclaration, Doc.eval_choice, eval_equalsPart (src := src) _ true rfl,
    eval_equalsPart (src := src) _ false rfl, importEqualsReply]
  cases h : staticImportReply src ctx pos with
  | fail why => cases why <;> rfl
  | hit pair p tr =>
    obtain ⟨kw, first⟩ := pair
    have hs := staticImport_seen h
    simp only [import_bind_hit, Bool.false_eq_true, ↓reduceIte, Read.eval_importPhase (src := src) hs,
      equalsBranch]
    cases Read.selectImportPhase src ctx first <;>
      simp [Derivation.append, import_bind_hit, prependReply_append, module_first_choice,
        module_last_choice, show ∀ (r : Rule) (l : String) (p : Nat),
          markReply r l p (.fail .miss : Reply Node) = .fail .miss by intros; rfl,
        show ∀ (f : Unit → Nat → Reply Node), bindReply (.fail .miss) f = .fail .miss by intros; rfl,
        show ∀ tr, prependReply tr (.fail .miss : Reply Node) = .fail .miss by intros; rfl]

end Spec.TypeScript.Full
