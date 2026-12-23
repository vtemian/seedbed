import Spec.TypeScript.Full.ModifierGroupBounds
import Spec.TypeScript.Full.NamedSignatureEval
import Spec.TypeScript.Full.SpreadRun

namespace Spec.TypeScript.Full

open Initial

def bareMember : Node → Bool
  | .mk _ .propertySignature (.optionalMany none _) _
  | .mk _ .methodSignature (.optionalMany none _) _
  | .mk _ .indexSignature (.optionalMany none _) _
  | .mk _ .getAccessor (.optionalMany none _) _
  | .mk _ .setAccessor (.optionalMany none _) _ => true
  | _ => false

theorem bareMember_span {n : Node} (h : bareMember n = true) (mods : Items Node) :
    (applyMemberModifiers mods n).span = modifiedSpan mods n.span := by
  obtain ⟨_, k, fs, _⟩ := n
  cases k <;> try contradiction
  all_goals cases fs; rfl

def modifiedMember (mods : Option (Items Node)) : Reply Node → Reply Node
  | .fail why => .fail why
  | .hit n q tr => .hit (match mods with
    | none => n
    | some xs => applyMemberModifiers xs n) q tr

def memberNamed (ctx : Context) (call : Call Value) (pos : Nat) :=
  markReply .type_member "named" pos (call .named_signature ctx pos)

def memberIndex (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .type_member "index" pos (call .index_signature ctx pos))
    (memberNamed ctx call pos)

def memberAccessor (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .type_member "accessor" pos (call .accessor_signature ctx pos))
    (memberIndex ctx call pos)

def memberWithModifiers (ctx : Context) (call : Call Value) (pos : Nat) :=
  bindReply (optReply pos (markReply .type_member "modifiers" pos (call .modifier_list ctx pos)))
    fun mods q => modifiedMember mods (memberAccessor ctx call q)

def readTypeMember (ctx : Context) (call : Call Value) (pos : Nat) :=
  choiceReply (markReply .type_member "signature" pos (call .call_signature ctx pos))
    (memberWithModifiers ctx call pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem run_incremental_type_member (d : Nat) (on : extra .type_member = true) :
    run (incremental extra) src (d + 1) .type_member ctx pos =
      readTypeMember ctx (run (incremental extra) src d) pos := by
  rw [run, incremental_step (body := typeMember) on rfl]
  let read := run (incremental extra) src d
  change eval src read ctx pos typeMember = readTypeMember ctx read pos
  rw [typeMember, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval, eval, eval_opt,
    eval_tag, ite_eq_left (by rfl), eval_ref, readTypeMember, memberWithModifiers]
  have body (q : Nat) : eval src read ctx q memberBody = memberAccessor ctx read q := by
    simp only [memberBody, eval_choice, eval_tag, eval_ref]
    rfl
  simp only [body]
  cases optReply pos (markReply .type_member "modifiers" pos (read .modifier_list ctx pos)) with
  | fail => rfl
  | hit mods q =>
    simp only [bindReply]
    cases memberAccessor ctx read q <;> rfl

theorem named_signature_bare
    (hit : run (incremental extra) src d .named_signature ctx pos = .hit v stop tr) :
    bareMember v = true ∧ v.flags = Flags.ofContext ctx := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos namedSignature = _ at full
    obtain ⟨_, _, tail, _, _, _, _, _, _, _, _, rfl, _⟩ := namedSignature_hit full
    cases tail <;> exact ⟨rfl, rfl⟩

theorem index_signature_bare
    (hit : run (incremental extra) src d .index_signature ctx pos = .hit v stop tr) :
    bareMember v = true ∧ v.flags = Flags.ofContext ctx := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos indexSignature = _ at full
    obtain ⟨_, _, ok, _⟩ := eval_tag_hit.mp full
    obtain ⟨⟨_, _, _, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp ok
    exact ⟨rfl, rfl⟩

private theorem choice_member {a b : Body .accessor_signature Node}
    (hit : eval src call ctx pos (.choice a b) = .hit v stop tr) :
    eval src call ctx pos a = .hit v stop tr ∨ eval src call ctx pos b = .hit v stop tr := by
  rw [eval] at hit
  split at hit
  · exact Or.inr hit
  · exact Or.inl hit

theorem accessor_signature_bare
    (hit : run (incremental extra) src d .accessor_signature ctx pos = .hit v stop tr) :
    bareMember v = true ∧ v.flags = Flags.ofContext ctx := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos accessorSignature = _ at full
    rcases choice_member full with h | rest
    · obtain ⟨_, _, ok, _⟩ := eval_tag_hit.mp h
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp ok
      exact ⟨rfl, rfl⟩
    rcases choice_member rest with h | rest
    · obtain ⟨_, _, ok, _⟩ := eval_tag_hit.mp h
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp ok
      exact ⟨rfl, rfl⟩
    rcases choice_member rest with h | h <;>
      obtain ⟨_, _, ok, _⟩ := eval_tag_hit.mp h <;>
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp ok <;> exact ⟨rfl, rfl⟩

end Spec.TypeScript.Full
