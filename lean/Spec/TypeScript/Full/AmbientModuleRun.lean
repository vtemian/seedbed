import Spec.TypeScript.Full.ModuleBlockRun
import Spec.TypeScript.Full.AttributeEntryRun
import Spec.TypeScript.Full.StatementStopRun

namespace Spec.TypeScript.Full

open Initial

def ambientValue (ctx : Context) (global : Bool) (start : Nat)
    (id : Node) (body : Option Node) (stop : Nat) : Node :=
  Node.moduleNode ⟨start, stop⟩ { Flags.ofContext ctx with globalAugmentation := global } id body

def ambientEnd (src : Source) (ctx : Context) (pos d : Nat) (global : Bool)
    (start : Nat) (id : Node) : Reply Node :=
  bindReply (checkedStopReply src ctx pos d) fun stop q =>
    .hit (ambientValue ctx global start id none stop) q {}

def ambientAfter (src : Source) (ctx : Context) (pos d : Nat) (global : Bool)
    (start : Nat) (id : Node) (block : Reply Node) : Reply Node :=
  match block with
  | .fail .miss => ambientEnd src ctx pos d global start id
  | .fail why => .fail why
  | .hit v stop tr => .hit (ambientValue ctx global start id (some v) v.span.stop) stop tr

def ambientReply (src : Source) (ctx : Context) (pos d : Nat) (read : Nat → Reply Node) :
    Reply Node :=
  markReply .ambient_module "quoted" pos
    (bindReply (importWord src ctx pos .kwModule) fun kw p =>
      bindReply (attributeText src ctx p) fun id q =>
        ambientAfter src ctx q d false kw.span.start id (read q))

def globalReply (src : Source) (ctx : Context) (pos d : Nat) (read : Nat → Reply Node) :
    Reply Node :=
  markReply .global_augmentation "global" pos <|
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .kwGlobal then
        bindReply (run grammar src d .identifier_reference ctx pos) fun id q =>
          ambientAfter src ctx q d true id.span.start id (read q)
      else .fail .miss

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {r : Rule}

private theorem eval_ambientAfter (global : Bool) (start : Nat) (id : Node) :
    bindReply (eval (owner := r) src (run (incremental extra) src d) ctx pos ambientModuleTail)
        (fun v q => .hit (ambientValue ctx global start id v.1 v.2) q {}) =
      ambientAfter src ctx pos d global start id
        (run (incremental extra) src d .module_block ctx pos) := by
  simp only [ambientModuleTail, eval_choice, eval_map, eval_ref, eval_incremental_checkedStop]
  cases run (incremental extra) src d .module_block ctx pos with
  | hit => simp [bindReply, choiceReply, ambientAfter, Derivation.append]
  | fail why =>
    cases why <;> try rfl
    simp only [choiceReply, bindReply, ambientAfter, ambientEnd]
    cases checkedStopReply src ctx pos d <;> simp [Derivation.append]

private theorem eval_ambientText (finish : Node → Nat → Reply Node) :
    bindReply (importToken src ctx pos .stringLiteral)
        (fun t p => finish (Node.inContext ctx t.span .stringLiteral (stringFields t)) p) =
      bindReply (attributeText src ctx pos) finish := by
  rw [importToken, attributeText]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases ht : t.kind = .stringLiteral <;> simp [ht, bindReply]

theorem run_incremental_ambient_module (d : Nat) (on : extra .ambient_module = true) :
    run (incremental extra) src (d + 1) .ambient_module ctx pos =
      ambientReply src ctx pos d (run (incremental extra) src d .module_block ctx) := by
  rw [run, incremental_step (body := ambientModule) on rfl]
  change eval src (run (incremental extra) src d) ctx pos ambientModule = _
  rw [ambientModule, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_importWord (by decide : TokenKind.kwModule ≠ .eof),
    eval_importToken (by decide : TokenKind.stringLiteral ≠ .eof), bindReply_assoc,
    bindReply_pure, ambientReply]
  congr 2
  funext kw p
  rw [← eval_ambientText]
  congr 1
  funext t q
  exact eval_ambientAfter false kw.span.start (Node.inContext ctx t.span .stringLiteral (stringFields t))

theorem run_incremental_global_augmentation (d : Nat) (on : extra .global_augmentation = true) :
    run (incremental extra) src (d + 1) .global_augmentation ctx pos =
      globalReply src ctx pos d (run (incremental extra) src d .module_block ctx) := by
  have same : run (incremental extra) src d .identifier_reference =
      run grammar src d .identifier_reference := incremental_available rfl
  rw [run, incremental_step (body := globalAugmentation) on rfl]
  change eval src (run (incremental extra) src d) ctx pos globalAugmentation = _
  rw [globalAugmentation, eval_tag, ite_eq_left (by rfl), eval_importMap, eval_seq,
    nextKind, eval, eval, globalReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hw : t.kind = .kwGlobal
    case neg => simp [hw, bindReply]
    simp only [beq_iff_eq, ite_eq_left hw, bindReply_pure, eval_seq, eval_ref,
      same, bindReply_assoc]
    congr 2
    funext id q
    exact eval_ambientAfter true id.span.start id

end Spec.TypeScript.Full
