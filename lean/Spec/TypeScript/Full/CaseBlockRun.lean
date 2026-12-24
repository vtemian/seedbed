import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SwitchRun

namespace Spec.TypeScript.Full

open Initial

def caseEntry (call : Call Value) (ctx : Context) (p : Nat) : Reply Node :=
  choiceReply (call .case_clause ctx p) (call .default_clause ctx p)

def caseBlockNode (ctx : Context) (start stop : Nat) (items : Items Node) : Node :=
  .inContext ctx ⟨start, stop⟩ .caseBlock (.many items .nil)

def caseClose (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right q =>
    .hit (caseBlockNode ctx start right.span.stop items) q {}

def caseRest (src : Read.Input) (ctx : Context) (call : Call Value)
    (start inside pos : Nat) (values : List Node) (fuel : Nat) : Reply Node :=
  bindReply (decoratorRest (caseEntry call ctx) inside pos values fuel) (caseClose src ctx start)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start inside d : Nat}
  {extra : Rule → Bool} {v : Node} {stop : Nat} {tr : Derivation}

theorem caseEntry_progress (lo : pos ≤ src.bytes.length)
    (hit : caseEntry (Read.run (incremental extra) src d) ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  unfold caseEntry at hit
  cases hc : Read.run (incremental extra) src d .case_clause ctx pos with
  | hit =>
    rw [hc] at hit
    cases hit
    exact Read.incremental_progress (r := .case_clause) rfl lo hc
  | fail why =>
    rw [hc] at hit
    cases why <;> first | exact Read.incremental_progress (r := .default_clause) rfl lo hit | cases hit

theorem caseRest_succ (values : List Node) (fuel : Nat) (lo : pos ≤ src.bytes.length) :
    let read := Read.run (incremental extra) src d
    caseRest src ctx read start inside pos values (fuel + 1) =
      match caseEntry read ctx pos with
      | .fail .miss => caseClose src ctx start ⟨⟨inside, pos⟩, values, false⟩ pos
      | .fail why => .fail why
      | .hit n q trace =>
        prependReply trace (caseRest src ctx read start inside q (values ++ [n]) fuel) := by
  dsimp only
  rw [caseRest, decoratorRest_succ _ _ _ _ _ (fun hit => (caseEntry_progress lo hit).1)]
  cases caseEntry (Read.run (incremental extra) src d) ctx pos with
  | fail why => cases why <;> first | rfl | exact bindReply_pure ..
  | hit n q trace =>
    dsimp only [caseRest]
    cases decoratorRest (caseEntry (Read.run (incremental extra) src d) ctx) inside q (values ++ [n]) fuel with
    | fail => rfl
    | hit items p other =>
      cases h : caseClose src ctx start items p <;>
        simp [bindReply, h, prependReply, Derivation.append]

theorem caseRest_step (values : List Node) (fuel : Nat) (lo : pos ≤ src.bytes.length) :
    let read := Read.run (incremental extra) src d
    let finish := caseClose src ctx start ⟨⟨inside, pos⟩, values, false⟩ pos
    let next := fun v q => caseRest src ctx read start inside q (values ++ [v]) fuel
    caseRest src ctx read start inside pos values (fuel + 1) =
      controlStep (read .case_clause ctx pos)
        (controlStep (read .default_clause ctx pos) finish next) next := by
  dsimp only
  rw [caseRest_succ values fuel lo, caseEntry]
  cases Read.run (incremental extra) src d .case_clause ctx pos with
  | hit => rfl
  | fail why =>
    cases why <;> rfl

private theorem eval_caseItems :
    Doc.eval src.entry src.bytes call ctx pos caseItems =
      decoratorRest (caseEntry call ctx) pos pos [] (src.bytes.length - pos + 1) := by
  simp only [caseItems, Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_here, Doc.eval_many, Doc.eval_choice,
    bindReply_assoc, bindReply_pure, decoratorRest]
  rw [show caseEntry call ctx = (fun q => choiceReply (call .case_clause ctx q)
    (call .default_clause ctx q)) by rfl]
  cases gather (fun p => choiceReply (call .case_clause ctx p) (call .default_clause ctx p))
    pos (src.bytes.length - pos + 1) <;> simp [bindReply, Derivation.append]

private theorem cut_caseItems :
    cutReply start (Doc.eval src.entry src.bytes call ctx pos caseItems) = Doc.eval src.entry src.bytes call ctx pos caseItems := by
  apply import_cut_stable
  rw [eval_caseItems (src := src), decoratorRest]
  cases hg : gather (caseEntry call ctx) pos (src.bytes.length - pos + 1) with
  | hit => simp
  | fail why =>
    cases why <;> simp
    exact False.elim (gather_committed hg)

theorem run_incremental_case_block (d : Nat) (on : extra .case_block = true) :
    Read.run (incremental extra) src (d + 1) .case_block ctx pos =
      markReply .case_block "braces" pos
        (bindReply (importToken src ctx pos .leftBrace) fun left p =>
          caseRest src ctx (Read.run (incremental extra) src d)
            left.span.start p p [] (src.bytes.length - p + 1)) := by
  rw [Read.incremental_step (body := caseBlock) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos caseBlock = _
  rw [caseBlock, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, cut_caseItems,
    eval_importToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightBrace ≠ .eof), import_cut_required,
    bindReply_assoc, bindReply_pure]
  simp only [eval_caseItems (src := src), caseRest, Enclosed.span]
  rfl

end Spec.TypeScript.Full
