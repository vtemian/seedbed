import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverNodeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

abbrev ChoiceRow := rule.NodeRule × String

inductive Chain (q : full.Request) : Step → List ChoiceRow → Prop where
  | last {k label} (plain : plainNode k = true) :
      Chain q (.Call (.Node k) q .Forward) [(k, label)]
  | more {k label next tail rest} (plain : plainNode k = true)
      (jump : retry q next = ok tail) (path : Chain q tail rest) :
      Chain q (.Call (.Node k) q (.Retry q next)) ((k, label) :: rest)

def chainReply (src : Full.Read.Input) (d : Nat) (ctx : Initial.Context) (owner : Rule)
    (pos : Nat) (rows : List ChoiceRow) : Initial.Reply Full.Node :=
  rows.foldr (fun row rest => Initial.choiceReply
    (Initial.markReply owner row.2 pos (nodeRun src d row.1 ctx pos)) rest) (.fail .miss)

variable {src : reader.Input} {q : full.Request} {s : full.Parser} {ctx : Initial.Context}
  {step : Step} {rows : List ChoiceRow}

theorem Children.node (ih : Children src q.depth.val) (k : rule.NodeRule)
    (plain : plainNode k = true) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) :
    enter src s q (.Node k) ⦃ next t => Delivers src q.depth.val (nodePost src s
      (nodeRun src.spec q.depth.val k ctx q.pos.val)) next t ⦄ := by
  have eligible : EntryContext src.spec s (rule.decode (.Node k)) q.context ctx := by
    cases k <;> first | exact hc | contradiction
  apply WP.spec_mono (ih s q (.Node k) ctx rfl hm eligible h)
  rintro ⟨next, t⟩ go
  exact go.mono fun _ _ post => (post_node k plain).mp post

private theorem final_choice (a : Initial.Reply Full.Node) :
    Initial.choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem Chain.delivers (path : Chain q step rows) (owner : Rule)
    (ih : Children src q.depth.val) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (chainReply src.spec q.depth.val ctx owner q.pos.val rows)) step s := by
  induction path generalizing s with
  | last plain =>
    simp only [chainReply, List.foldr, final_choice]
    exact Delivers.forward (ih.node _ plain hm hc h) quiet
  | more plain jump _ recurs =>
    rw [chainReply, List.foldr_cons]
    apply Delivers.choice (quiet := quiet) (ih.node _ plain hm hc h)
    intro t ext _
    rw [jump, WP.spec_ok]
    exact recurs (hm.trans (congrArg specMode ext.1.symm)) ext.2.1

end seedbed_typescript.parser.driver
