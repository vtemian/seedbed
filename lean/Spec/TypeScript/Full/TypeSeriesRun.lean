import Spec.TypeScript.Full.TypeSeriesRest
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

namespace TypeSeries

variable {s : TypeSeries} {member : Body s.owner Node}
  {first leading more : Alternative s.owner}

private def afterStart (s : TypeSeries) (src : Source) (ctx : Context)
    (call : Call Value) (pos : Nat) (entry : Reply (Option Token × Node)) : Reply Node :=
  match entry with
  | .fail why => .fail why
  | .hit (lead, head) q tr =>
    prependReply tr (s.rest src ctx call pos (lead.map (·.span.start)) [] head q (src.length - q + 1))

private theorem eval_afterStart (a : enabled _ first ctx = true)
    (b : enabled _ leading ctx = true) (lab : first.val = "first") (pre : leading.val = "leading")
    (h : ∀ p, eval src call ctx p member = s.read call ctx p) :
    s.afterStart src ctx call pos (eval src call ctx pos (s.start first leading member)) =
      s.reply src ctx call pos := by
  rw [TypeSeries.start, eval_choice, eval_tag, eval_tag, ite_eq_left a, ite_eq_left b,
    lab, pre, eval, eval, h, reply]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [TypeSeries.next, eval, tok, hs, markReply, choiceReply, afterStart]
  | ok t =>
    by_cases hk : t.kind = s.token
    · simp only [eval_next h hs hk, ite_eq_left hk]
      cases he : s.operand src ctx call t.span.stop with
      | hit => rfl
      | fail why => cases why <;> first | rfl | exact False.elim (operand_committed he)
    · simp only [eval_next_miss hs hk, ite_eq_right hk]
      cases s.read call ctx pos <;> rfl

private theorem built (lead : Option Token) (head : Node) (xs : List Node) (stop : Nat) :
    s.build ctx pos lead head xs stop =
      if (lead.map (·.span.start)).isNone && xs.isEmpty then head else
        s.wrap ctx pos ⟨(lead.map (·.span.start)).getD head.span.start, stop⟩ (head :: xs) := by
  cases s <;> cases lead <;> cases xs <;> rfl

theorem eval_reply (s : TypeSeries) (first leading more : Alternative s.owner)
    (member : Body s.owner Node)
    (a : enabled _ first ctx = true) (b : enabled _ leading ctx = true) (c : enabled _ more ctx = true)
    (lab : first.val = "first") (pre : leading.val = "leading") (post : more.val = "more")
    (h : ∀ p, eval src call ctx p member = s.read call ctx p) :
    eval src call ctx pos (typeSeries s first leading more member) = s.reply src ctx call pos := by
  rw [← eval_afterStart a b lab pre h, typeSeries, eval_mapWithContext]
  simp only [eval_seq, eval_here, eval_many, eval_tail more c post h, bindReply_pure]
  cases eval src call ctx pos (s.start first leading member) with
  | fail => rfl
  | hit pair q tr =>
    obtain ⟨lead, head⟩ := pair
    simp only [afterStart, rest, bindReply]
    cases gather (s.step src ctx call) q (src.length - q + 1) <;>
      simp [prependReply, built, Derivation.append]

end TypeSeries

theorem run_incremental_intersection_type (d : Nat) (on : extra .intersection_type = true) :
    run (incremental extra) src (d + 1) .intersection_type ctx pos =
      TypeSeries.reply .intersection src ctx (run (incremental extra) src d) pos := by
  rw [run, incremental_step (body := intersectionType) on rfl]
  exact TypeSeries.eval_reply .intersection ⟨"first", by decide⟩ ⟨"leading", by decide⟩
    ⟨"more", by decide⟩ (.ref .type_operator) rfl rfl rfl rfl rfl rfl
    (fun p => eval_ref src (run (incremental extra) src d) ctx p .type_operator)

theorem run_incremental_union_type (d : Nat) (on : extra .union_type = true) :
    run (incremental extra) src (d + 1) .union_type ctx pos =
      TypeSeries.reply .union src ctx (run (incremental extra) src d) pos := by
  rw [run, incremental_step (body := unionType) on rfl]
  exact TypeSeries.eval_reply .union ⟨"first", by decide⟩ ⟨"leading", by decide⟩
    ⟨"more", by decide⟩ (.ref .intersection_type) rfl rfl rfl rfl rfl rfl
    (fun p => eval_ref src (run (incremental extra) src d) ctx p .intersection_type)

end Spec.TypeScript.Full
