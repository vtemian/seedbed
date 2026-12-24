import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionStartRun

namespace Spec.TypeScript.Full

open Initial

def functionExpressionReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value) :
    Reply Node :=
  let c := ctx.enter .expression
  match importWord src c pos .kwFunction with
  | .fail .miss => functionRoute src ctx pos d call true true (functionAsyncStart src c pos)
  | .fail why => .fail why
  | .hit kw p tr => prependReply tr
      (functionStarRead src ctx pos d call true false kw.span.start none p)

def functionDeclarationReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value) :
    Reply Node :=
  bindReply (importWord src ctx pos .kwFunction) fun kw p =>
    functionStarRead src ctx pos d call false ctx.flags.asyncModifier kw.span.start none p

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {extra : Rule → Bool}

private theorem expression_part (label : Alternative .function_expression) (a g : Bool)
    (active : enabled .function_expression label ctx = true)
    (tag : label.val = functionLabel a g) :
    Doc.eval src.entry src.bytes call ctx pos (functionExpressionPart label (functionKind a g)) =
      functionPartReply src ctx pos d call true a g
        (if a then functionAsyncStart src (ctx.enter .expression) pos
         else functionPlainStart (importWord src (ctx.enter .expression) pos .kwFunction)) := by
  simp only [functionExpressionPart, Doc.eval_tag, ite_eq_left active, tag, Doc.eval_importMap,
    Doc.eval_within, Doc.eval_seq, Doc.eval_cut, eval_functionStar (src := src), eval_functionExpressionStart (src := src),
    functionKind_async, functionKind_generator, bindReply_assoc, bindReply_pure,
    functionPartReply, functionRule, ↓reduceIte]
  congr 1
  congr 1
  funext first p
  congr 1
  funext star q
  exact eval_functionExpressionTail (src := src) first.1 first.2 star

private theorem declaration_part (label : Alternative .function_declaration) (a g : Bool)
    (active : enabled .function_declaration label ctx = true)
    (tag : label.val = functionLabel a g) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
        (functionDeclarationPart label (functionKind a g)) =
      functionPartReply src ctx pos d (Read.run (incremental extra) src d) false a g
        (functionPlainStart (functionKeyword src ctx pos a)) := by
  simp only [functionDeclarationPart, Doc.eval_tag, ite_eq_left active, tag, Doc.eval_importMap,
    Doc.eval_seq, Doc.eval_cut, eval_functionStar (src := src), eval_functionKeyword (src := src), import_cut_bind, import_cut_hit,
    functionKind_async, functionKind_generator, bindReply_assoc, bindReply_pure,
    functionPartReply, functionPlainStart, functionRule, Bool.false_eq_true, ↓reduceIte]
  congr 1
  congr 1
  funext kw p
  congr 1
  funext star q
  have eq := eval_functionDeclarationTail (src := src) (d := d) (ctx := ctx) (pos := q)
    (extra := extra) (kind := functionKind a g) kw star
  simp only [Doc.eval_seq, import_cut_bind, import_cut_hit, bindReply_assoc, bindReply_pure] at eq
  exact eq

theorem run_incremental_function_expression (d : Nat)
    (on : extra .function_expression = true) :
    Read.run (incremental extra) src (d + 1) .function_expression ctx pos =
      functionExpressionReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := functionExpression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos functionExpression = _
  rw [functionExpression, Doc.eval_choice, Doc.eval_choice, Doc.eval_choice]
  erw [expression_part (d := d) ⟨"ordinary", by decide⟩ false false rfl rfl,
    expression_part (d := d) ⟨"generator", by decide⟩ false true rfl rfl,
    expression_part (d := d) ⟨"async", by decide⟩ true false rfl rfl,
    expression_part (d := d) ⟨"async_generator", by decide⟩ true true rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [functionRoutes _ _ (functionPlain_unmarked _) functionAsync_unmarked,
    functionExpressionReply]
  cases importWord src (ctx.enter .expression) pos .kwFunction with
  | fail why => cases why <;> rfl
  | hit kw p tr =>
    simp only [functionPlainStart, bindReply, Derivation.append, List.append_nil]
    rw [function_plain_first]
    exact import_bind_hit _ _ _ _

theorem run_incremental_function_declaration (d : Nat)
    (on : extra .function_declaration = true) :
    Read.run (incremental extra) src (d + 1) .function_declaration ctx pos =
      functionDeclarationReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := functionDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos functionDeclaration = _
  rw [functionDeclaration, Doc.eval_choice, Doc.eval_choice, Doc.eval_choice]
  erw [declaration_part ⟨"ordinary", by decide⟩ false false rfl rfl,
    declaration_part ⟨"generator", by decide⟩ false true rfl rfl,
    declaration_part ⟨"async", by decide⟩ true false rfl rfl,
    declaration_part ⟨"async_generator", by decide⟩ true true rfl rfl,
    functionRoutes _ _ (functionKeyword_unmarked _) (functionKeyword_unmarked _),
    functionDeclarationReply]
  unfold functionKeyword
  cases importWord src ctx pos .kwFunction with
  | fail why => cases why <;> rfl
  | hit kw p tr =>
    cases ctx.flags.asyncModifier <;>
      simp only [show (false == false) = true by rfl, show (true == true) = true by rfl,
        show (false == true) = false by rfl, show (true == false) = false by rfl, Bool.false_eq_true,
        ↓reduceIte, functionPlainStart, bindReply, Derivation.append, List.append_nil]
    · rw [function_plain_first]
      rfl
    · rfl

end Spec.TypeScript.Full
