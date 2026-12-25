import Proofs.TypeScript.Parser.DriverObjectEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_entry

open Spec.TypeScript

def Candidate.rule : Candidate → rule.NodeRule
  | .Getter => .GetAccessor
  | .Setter => .SetAccessor
  | .Method => .MethodDeclaration

def Candidate.label : Candidate → String
  | .Getter => "getter"
  | .Setter => "setter"
  | .Method => "method"

def Candidate.answer (src : reader.Input) (q : full.Request) (ctx : Initial.Context) (c : Candidate) :=
  Initial.markReply .property c.label q.pos.val
    (nodeRun src.spec q.depth.val c.rule (ctx.enter .objectMember) q.pos.val)

abbrev memberChild (q : full.Request) :=
  {q with context := {q.context with class_member := none}}

private theorem resume_other (src : reader.Input) (t : full.Parser) (q : full.Request)
    (c : Candidate) (r : Reply) (ne : r ≠ .Err (.Parse .Miss)) :
    driver.resume src t (.Signatures (.Candidate q c)) r = ok (.Done r, t) := by
  simp only [driver.resume, resume_signature, after_member]
  cases r with
  | Ok => simp
  | Err err =>
    cases err with
    | Pending => simp
    | Parse e =>
      cases e
      case Miss => contradiction
      all_goals simp

private theorem choose (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (c : Candidate) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val)
    (next : Initial.Reply Full.Node)
    (rest : ∀ t : full.Parser, full.Extends s t → t.log.entries = s.log.entries →
      after_member src t q c (.Err (.Parse .Miss)) ⦃ k u =>
        Data src t q q.pos.val next k u ⦄) :
    try_member q c ⦃ k => Data src s q q.pos.val
      (Initial.choiceReply (c.answer src q ctx) next) k s ⦄ := by
  have eq : try_member q c = ok (.Call (.Node c.rule) (memberChild q)
      (.Signatures (.Candidate q c))) := by cases c <;> exact Std.bind_ok _ _
  rw [eq, WP.spec_ok]
  have scope : (memberChild q).context = full.project (ctx.enter .objectMember) := by
    simp only [hc]
    rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := memberChild q) (ctx := ctx.enter .objectMember) c.rule
      (by cases c <;> rfl) hm scope h)
  intro r t post
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, same, absent⟩ := post
    have samePos : (memberChild q).pos = q.pos := rfl
    have sameDepth : (memberChild q).depth = q.depth := rfl
    rw [samePos, sameDepth] at absent
    simp only [driver.resume, resume_signature, Candidate.answer, absent, Initial.markReply,
      Initial.choiceReply]
    apply WP.spec_mono (rest t ext same)
    rintro ⟨k, u⟩ result
    exact result.mono fun _ _ reply => dispatch.StagePost.retry ext same reply
  rw [resume_other _ _ _ _ _ miss, WP.spec_ok]
  exact Delivers.done ((dispatch.StagePost.tagged post .property c.label q.pos.val).keep miss next)

theorem fallback_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    fallback q ⦃ next => Data src s q q.pos.val
      (Full.propertyFallback src.spec ctx q.pos.val q.depth.val Full.driverRules)
      next s ⦄ := by
  let dataAnswer := Full.dataReply src.spec ctx q.pos.val q.depth.val Full.driverRules
  let methodAnswer := Initial.choiceReply (Candidate.Method.answer src q ctx) dataAnswer
  let setAnswer := Initial.choiceReply (Candidate.Setter.answer src q ctx) methodAnswer
  rw [fallback]
  apply choose src s q ctx .Getter hm hc h ih setAnswer
  intro t ht _
  have mt := hm.trans (congrArg specMode ht.1.symm)
  simp [after_member]
  refine WP.spec_bind (choose src t q ctx .Setter mt hc ht.2.1 ih methodAnswer ?_) ?_
  rotate_left
  · intro k tail
    rw [WP.spec_ok]
    exact tail
  intro u hu _
  have mu := mt.trans (congrArg specMode hu.1.symm)
  simp [after_member]
  refine WP.spec_bind (choose src u q ctx .Method mu hc hu.2.1 ih dataAnswer ?_) ?_
  rotate_left
  · intro k tail
    rw [WP.spec_ok]
    exact tail
  intro v hv _
  simp [after_member]
  exact data_spec src v q ctx (mu.trans (congrArg specMode hv.1.symm)) hc hv.2.1 h32 ih

end seedbed_typescript.parser.driver.object_entry
