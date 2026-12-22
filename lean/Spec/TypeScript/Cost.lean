import Spec.TypeScript.GatherRequests

namespace Spec.TypeScript.Initial.Cost

abbrev Charge := Rule → Context → Nat → Nat

variable {Out : Rule → Type} {r : Rule}

def requests (src : Source) (call : Call Out) (charge : Charge) (ctx : Context) (pos : Nat) :
    {α : Type} → Form Out r α → Nat
  | _, .here | _, .context | _, .source => 0
  | _, .peek _ | _, .numberAhead | _, .stringAhead | _, .malformedToken | _, .tok _ _ | _, .name _ _ => 1
  | _, .ref s => charge s ctx pos
  | _, .within scope a => requests src call charge (ctx.enter scope) pos a
  | _, .seq a b =>
    requests src call charge ctx pos a +
      match eval src call ctx pos a with
      | .fail _ => 0
      | .hit _ q _ => requests src call charge ctx q b
  | _, .scopedSeq scope a b =>
    requests src call charge ctx pos a +
      match eval src call ctx pos a with
      | .fail _ => 0
      | .hit x q _ => requests src call charge (ctx.enter (scope x)) q b
  | _, .suffix allow head tail =>
    requests src call charge ctx pos head +
      match eval src call ctx pos head with
      | .fail _ => 0
      | .hit x q _ => if allow ctx x then requests src call charge ctx q tail else 0
  | _, .choice a b =>
    requests src call charge ctx pos a +
      match eval src call ctx pos a with
      | .fail .miss => requests src call charge ctx pos b
      | _ => 0
  | _, .tag name a => if enabled r name ctx then requests src call charge ctx pos a else 0
  | _, .map _ a | _, .guard _ a | _, .validate _ a | _, .look a | _, .observe a | _, .attempt a | _, .cut a =>
    requests src call charge ctx pos a
  | _, .many a =>
    gatherRequests (fun q => eval src call ctx q a)
      (fun q => requests src call charge ctx q a) pos (src.length - pos + 1)
  | _, .through done a =>
    gatherThroughRequests done (fun q => eval src call ctx q a)
      (fun q => requests src call charge ctx q a) pos (src.length - pos + 1)

def requestsFrom (g : Grammar Out) (src : Source) : Nat → Option Nat → Charge
  | 0, _ => fun _ _ _ => 0
  | depth + 1, entry => fun s ctx pos =>
    match g s with
    | none => 0
    | some body =>
      let start := jsdocEntry entry s pos
      requests src (runFrom g src depth start) (requestsFrom g src depth start)
        ctx pos (body.inJSDoc start)

def runRequests (g : Grammar Out) (src : Source) (depth : Nat) : Charge :=
  requestsFrom g src depth none

def fileRequests (g : Grammar Out) (src : Source) (ctx : Context) (depth : Nat) : Nat :=
  runRequests g src depth .file ctx 0 +
    match run g src depth .file ctx 0 with
    | .hit .. => 1
    | .fail _ => 0

def width (len : Nat) : {α : Type} → Form Out r α → Nat
  | _, .here | _, .context | _, .source => 0
  | _, .peek _ | _, .numberAhead | _, .stringAhead | _, .malformedToken | _, .tok _ _ | _, .name _ _ | _, .ref _ => 1
  | _, .seq a b | _, .scopedSeq _ a b | _, .suffix _ a b | _, .choice a b =>
    width len a + width len b
  | _, .within _ a | _, .tag _ a | _, .map _ a | _, .guard _ a | _, .validate _ a
  | _, .look a | _, .observe a | _, .attempt a | _, .cut a => width len a
  | _, .many a | _, .through _ a => (len + 1) * width len a

theorem width_inJSDoc (len : Nat) (entry : Option Nat) {α : Type} (a : Form Out r α) :
    width len (a.inJSDoc entry) ≤ width len a * 2 := by
  cases entry with
  | none =>
    rw [Nat.mul_two]
    exact Nat.le_add_right _ _
  | some p =>
    change width len (a.jsdoc p) ≤ width len a * 2
    induction a <;> rw [Form.jsdoc]
    case here | context | source | numberAhead | stringAhead | malformedToken => exact Nat.le_refl _
    case ref => exact Nat.le_succ 1
    case peek | tok | name =>
      unfold jsdocToken
      split
      · exact Nat.le_succ 1
      · exact Nat.le_refl _
    case seq _ _ ia ib | scopedSeq _ _ _ ia ib | suffix _ _ _ ia ib | choice _ _ ia ib =>
      rw [width, width, Nat.add_mul]
      exact Nat.add_le_add ia ib
    case within _ _ ih | tag _ _ ih | map _ _ ih | guard _ _ ih | validate _ _ ih
        | look _ ih | observe _ ih | attempt _ ih | cut _ ih => exact ih
    case many _ ih | through _ _ ih =>
      rw [width, width, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih

theorem requests_bound {charge : Charge} {b : Nat} (hb : 1 ≤ b) (hc : ∀ s c p, charge s c p ≤ b)
    (src : Source) (call : Call Out) (ctx : Context) (pos : Nat) {α : Type} (a : Form Out r α) :
    requests src call charge ctx pos a ≤ width src.length a * b := by
  induction a generalizing ctx pos <;> rw [requests, width]
  case here | context | source => exact Nat.zero_le _
  case peek | numberAhead | stringAhead | malformedToken | tok | name => simpa only [Nat.one_mul] using hb
  case ref s => simpa only [Nat.one_mul] using hc s ctx pos
  case within scope _ ih => exact ih (ctx.enter scope) pos
  case seq _ _ ia ib | scopedSeq _ _ _ ia ib | choice _ _ ia ib =>
    rw [Nat.add_mul]
    apply Nat.add_le_add (ia ctx pos)
    split <;> first | exact ib _ _ | exact Nat.zero_le _
  case suffix _ _ _ ia ib =>
    rw [Nat.add_mul]
    apply Nat.add_le_add (ia ctx pos)
    split
    · exact Nat.zero_le _
    split <;> first | exact ib ctx _ | exact Nat.zero_le _
  case tag _ _ ih => split <;> first | exact ih ctx pos | exact Nat.zero_le _
  case map _ _ ih | guard _ _ ih | validate _ _ ih | look _ ih | observe _ ih | attempt _ ih | cut _ ih =>
    exact ih ctx pos
  case many _ ih =>
    rw [Nat.mul_assoc]
    exact Nat.le_trans (gatherRequests_bound (ih ctx) pos _)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _)))
  case through _ _ ih =>
    rw [Nat.mul_assoc]
    exact Nat.le_trans (gatherThroughRequests_bound (ih ctx) pos _)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _)))

def ruleWidth (g : Grammar Out) (len : Nat) (s : Rule) : Nat :=
  match g s with
  | none => 0
  | some body => width len body * 2

def factor (g : Grammar Out) (len : Nat) : Nat :=
  (1 :: allRules.map (ruleWidth g len)).max (by simp)

theorem factor_pos (g : Grammar Out) (len : Nat) : 1 ≤ factor g len :=
  List.le_max_of_mem List.mem_cons_self

theorem inJSDoc_le_factor {g : Grammar Out} {body : Grammar.body Out r}
    (len : Nat) (h : g r = some body) (entry : Option Nat) :
    width len (body.inJSDoc entry) ≤ factor g len := by
  apply Nat.le_trans (width_inJSDoc len entry body)
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨r, rules_complete r, by rw [ruleWidth, h]⟩

theorem width_le_factor {g : Grammar Out} {body : Grammar.body Out r}
    (len : Nat) (h : g r = some body) : width len body ≤ factor g len :=
  inJSDoc_le_factor len h none

theorem requestsFrom_bound (g : Grammar Out) (src : Source) (depth : Nat) (entry : Option Nat)
    (s : Rule) (ctx : Context) (pos : Nat) :
    requestsFrom g src depth entry s ctx pos ≤ factor g src.length ^ depth := by
  induction depth generalizing entry s ctx pos with
  | zero => exact Nat.zero_le _
  | succ depth ih =>
    simp only [requestsFrom, Nat.pow_succ']
    split
    · exact Nat.zero_le _
    next body h =>
      let start := jsdocEntry entry s pos
      exact Nat.le_trans (requests_bound (Nat.one_le_pow depth _ (factor_pos g src.length))
        (ih start) src (runFrom g src depth start) ctx pos (body.inJSDoc start))
        (Nat.mul_le_mul_right _ (inJSDoc_le_factor _ h start))

theorem runRequests_bound (g : Grammar Out) (src : Source) (depth : Nat) (s : Rule)
    (ctx : Context) (pos : Nat) :
    runRequests g src depth s ctx pos ≤ factor g src.length ^ depth :=
  requestsFrom_bound g src depth none s ctx pos

theorem fileRequests_bound (g : Grammar Out) (src : Source) (ctx : Context) (depth : Nat) :
    fileRequests g src ctx depth ≤ factor g src.length ^ depth + 1 := by
  apply Nat.add_le_add (runRequests_bound g src depth .file ctx 0)
  split <;> decide

end Spec.TypeScript.Initial.Cost
