import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem run_incremental_type_member (d : Nat) (on : extra .type_member = true) :
    Read.run (incremental extra) src (d + 1) .type_member ctx pos =
      readTypeMember ctx (Read.run (incremental extra) src d) pos := by
  rw [Read.incremental_step (body := typeMember) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos typeMember = readTypeMember ctx read pos
  rw [typeMember, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, Doc.eval, Doc.eval, Doc.eval_opt,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, readTypeMember, memberWithModifiers]
  have body (q : Nat) : Doc.eval src.entry src.bytes read ctx q memberBody = memberAccessor ctx read q := by
    simp only [memberBody, Doc.eval_choice, Doc.eval_tag, Doc.eval_ref]
    rfl
  simp only [body]
  cases optReply pos (markReply .type_member "modifiers" pos (read .modifier_list ctx pos)) with
  | fail => rfl
  | hit mods q =>
    simp only [bindReply]
    cases memberAccessor ctx read q <;> rfl

theorem named_signature_bare
    (hit : Read.run (incremental extra) src d .named_signature ctx pos = .hit v stop tr) :
    bareMember v = true ∧ v.flags = Flags.ofContext ctx := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namedSignature = _ at full
    obtain ⟨_, _, tail, _, _, _, _, _, _, _, _, rfl, _⟩ := namedSignature_hit full
    cases tail <;> exact ⟨rfl, rfl⟩

theorem index_signature_bare
    (hit : Read.run (incremental extra) src d .index_signature ctx pos = .hit v stop tr) :
    bareMember v = true ∧ v.flags = Flags.ofContext ctx := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos indexSignature = _ at full
    obtain ⟨_, _, ok, _⟩ := Doc.eval_tag_hit.mp full
    obtain ⟨⟨_, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp ok
    exact ⟨rfl, rfl⟩

private theorem choice_member {a b : Body .accessor_signature Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.choice a b) = .hit v stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit v stop tr ∨ Doc.eval src.entry src.bytes call ctx pos b = .hit v stop tr := by
  rw [Doc.eval] at hit
  split at hit
  · exact Or.inr hit
  · exact Or.inl hit

theorem accessor_signature_bare
    (hit : Read.run (incremental extra) src d .accessor_signature ctx pos = .hit v stop tr) :
    bareMember v = true ∧ v.flags = Flags.ofContext ctx := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos accessorSignature = _ at full
    rcases choice_member full with h | rest
    · obtain ⟨_, _, ok, _⟩ := Doc.eval_tag_hit.mp h
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp ok
      exact ⟨rfl, rfl⟩
    rcases choice_member rest with h | rest
    · obtain ⟨_, _, ok, _⟩ := Doc.eval_tag_hit.mp h
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp ok
      exact ⟨rfl, rfl⟩
    rcases choice_member rest with h | h <;>
      obtain ⟨_, _, ok, _⟩ := Doc.eval_tag_hit.mp h <;>
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp ok <;> exact ⟨rfl, rfl⟩

end Spec.TypeScript.Full
