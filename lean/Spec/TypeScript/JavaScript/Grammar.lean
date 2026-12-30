import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.JavaScript.FileKind

namespace Spec.TypeScript.JavaScript

open Initial (Grammar Form Ranks advances guarded)

inductive Language where
  | typescript
  | javascript (goal : SourceType)
  deriving DecidableEq, Repr

def Language.typed : Language → Bool
  | .typescript => true
  | .javascript _ => false

def typedAngle : Rule → Bool
  | .type_arguments_in_expression | .type_arguments | .type_parameters | .type_assertion => true
  | _ => false

def typedOnly (r : Rule) : Bool := typedAngle r || r == .type

variable {Out : Rule → Type} {r : Rule}

def disabled (body : Grammar.body Out r) : Grammar.body Out r :=
  .map Prod.snd (.seq (.guard (fun _ _ => false) .context) body)

def specialize (lang : Language) (g : Grammar Out) : Grammar Out :=
  fun s => if typedOnly s && !lang.typed then (g s).map disabled else g s

def grammar (lang : Language) : Grammar Full.Value := specialize lang Full.grammar

theorem specialize_typescript (g : Grammar Out) : specialize .typescript g = g := by
  funext s
  simp [specialize, Language.typed]

theorem typescript : grammar .typescript = Full.grammar := specialize_typescript _

theorem typescript_run (src : Source) (d : Nat) (entry : Option Nat) :
    Initial.runFrom (grammar .typescript) src d entry =
      Initial.runFrom Full.grammar src d entry := by rw [typescript]

theorem typescript_file (src : Source) (ctx : Initial.Context) (d : Nat) :
    Initial.runFile (grammar .typescript) src ctx d =
      Initial.runFile Full.grammar src ctx d := by rw [typescript]

theorem disabled_miss (body : Grammar.body Out r) (src : Source) (call : Initial.Call Out)
    (ctx : Initial.Context) (pos : Nat) (entry : Option Nat) :
    Initial.eval src call ctx pos ((disabled body).inJSDoc entry) = .fail .miss := by
  cases entry <;> rfl

theorem typed_miss (goal : SourceType) (src : Source) (d : Nat) (entry : Option Nat)
    (ctx : Initial.Context) (pos : Nat) (h : typedOnly r = true) :
    Initial.runFrom (grammar (.javascript goal)) src (d + 1) entry r ctx pos = .fail .miss := by
  have present : (Full.grammar r).isSome = true := by
    rcases Bool.or_eq_true_iff.mp h with angle | ty
    · unfold typedAngle at angle
      split at angle <;> first | contradiction | rfl
    · have eq : r = .type := eq_of_beq ty
      subst r
      rfl
  obtain ⟨body, hb⟩ := Option.isSome_iff_exists.mp present
  rw [Initial.runFrom]
  have hg : grammar (.javascript goal) r = some (disabled body) := by
    simp [grammar, specialize, h, Language.typed, hb]
  simp only [hg]
  exact disabled_miss _ _ _ _ _ _

theorem angle_miss (goal : SourceType) (src : Source) (d : Nat) (entry : Option Nat)
    (ctx : Initial.Context) (pos : Nat) (h : typedAngle r = true) :
    Initial.runFrom (grammar (.javascript goal)) src (d + 1) entry r ctx pos = .fail .miss :=
  typed_miss goal src d entry ctx pos (by simp [typedOnly, h])

theorem specialize_present (lang : Language) (g : Grammar Out) (s : Rule) :
    (specialize lang g s).isSome = (g s).isSome := by
  unfold specialize
  split <;> simp

theorem specialize_guarded {α : Type} (lang : Language) (d : Ranks) (g : Grammar Out)
    (after : Bool) (a : Form Out r α) :
    guarded d (specialize lang g) after a = guarded d g after a := by
  induction a generalizing after <;> simp only [guarded, specialize_present, *]

theorem specialize_checked (lang : Language) (d : Ranks) (g : Grammar Out) (s : Rule) :
    d.checked (specialize lang g) s = d.checked g s := by
  rw [Ranks.checked, Ranks.checked]
  simp only [specialize_guarded]
  unfold specialize
  cases typedOnly s <;> cases lang <;> cases g s <;> rfl

theorem grammar_checked (lang : Language) (s : Rule) : Full.ranks.checked (grammar lang) s = true :=
  (specialize_checked lang _ _ s).trans (Full.grammar_checked s)

open Initial.Graph

theorem inspect_disabled (body : Grammar.body Out r) :
    inspect none [] (disabled body) = inspect none [] body := by
  simp only [disabled, inspect, bind, Except.bind, pure, Except.pure]
  cases inspect none [] body <;> rfl

theorem describe_specialize (lang : Language) (g : Grammar Out) (s : Rule) :
    describe (specialize lang g) s = describe g s := by
  cases h : typedOnly s <;> cases lang <;> cases hg : g s <;>
    simp [describe, specialize, h, hg, Language.typed, inspect_disabled]

theorem closed_specialize (lang : Language) (g : Grammar Out) (keep : Rule → Bool) :
    closed (specialize lang g) keep = closed g keep := by
  simp only [closed, closedAt, describe_specialize, specialize_present]

theorem grammar_closed (lang : Language) :
    closed (grammar lang) (fun s => (grammar lang s).isSome) = true := by
  simp only [grammar, closed_specialize, specialize_present, Full.grammar_closed]

end Spec.TypeScript.JavaScript
