import Spec.TypeScript.Full.VariableListRun

namespace Spec.TypeScript.Full

open Initial

def resourceDeclarations (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  choiceReply (markReply .declaration_list "using" pos (call .using_declaration ctx pos))
    (markReply .declaration_list "await_using" pos (call .await_using_declaration ctx pos))

def declarationListReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  let word := variableWord src ctx (call .variable_declaration ctx)
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwVar then markReply .declaration_list "var" pos (word .var pos .kwVar)
    else if t.kind = .kwLet then markReply .declaration_list "let" pos (word .letBinding pos .kwLet)
    else if t.kind = .kwConst then markReply .declaration_list "const" pos (word .const pos .kwConst)
    else resourceDeclarations ctx pos call

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {t : Token}

private theorem choose_word (label : String) (key : TokenKind) (kind : DeclarationKind)
    (read : Nat → Reply Node) (rest : Reply Node)
    (seen : scan src pos .normal ctx.mode = .ok t) :
    choiceReply (markReply .declaration_list label pos (variableWord src ctx read kind pos key)) rest =
      if t.kind = key then
        markReply .declaration_list label pos (variableWord src ctx read kind pos key) else rest := by
  simp only [variableWord, importWord, seen]
  split
  · split
    · rfl
    simp only [import_bind_hit]
    cases h : variableContents src ctx read kind t.span.start t.span.stop with
    | fail why => cases why <;> first | rfl | exact False.elim (variableContents_committed h)
    | hit => rfl
  · rfl

theorem eval_declarationList :
    eval src call ctx pos declarationList = declarationListReply src ctx pos call := by
  let word := variableWord src ctx (call .variable_declaration ctx)
  have reduced : eval src call ctx pos declarationList =
      (choiceReply (markReply .declaration_list "var" pos (word .var pos .kwVar)) <|
      choiceReply (markReply .declaration_list "let" pos (word .letBinding pos .kwLet)) <|
      choiceReply (markReply .declaration_list "const" pos (word .const pos .kwConst)) <|
        resourceDeclarations ctx pos call) := by
    simp only [declarationList, eval_choice, eval_tag, eval_variableList,
      eval_importWord (k := .kwVar) (by decide), eval_importWord (k := .kwLet) (by decide),
      eval_importWord (k := .kwConst) (by decide), eval_ref]
    rfl
  rw [reduced, declarationListReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [word, variableWord, importWord, hs, bindReply, choiceReply, markReply]
  | ok t =>
    dsimp only [word]
    rw [choose_word _ _ _ _ _ hs, choose_word _ _ _ _ _ hs, choose_word _ _ _ _ _ hs]

theorem run_incremental_declaration_list (d : Nat) (on : extra .declaration_list = true) :
    run (incremental extra) src (d + 1) .declaration_list ctx pos =
      declarationListReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := declarationList) on rfl]
  exact eval_declarationList (call := run (incremental extra) src d)

end Spec.TypeScript.Full
