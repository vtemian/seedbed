import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.JavaScript.Chain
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

def disabled {α : Type} (body : Form Out r α) : Form Out r α :=
  .map Prod.snd (.seq (.guard (fun _ _ => false) .context) body)

def excludeChoices (skip : String → Bool) : {α : Type} → Form Out r α → Form Out r α
  | _, .choice a b => .choice (excludeChoices skip a) (excludeChoices skip b)
  | _, .tag name a => if skip name.val then disabled (.tag name a) else .tag name a
  | _, a => a

def genericArrow (label : String) : Bool := label == "generic" || label == "async_generic"

def optionalAccess (s : Rule) : Bool := s == .optional_suffix || s == .optional_chain

def specialize (lang : Language) (g : Grammar Out) : Grammar Out :=
  fun s =>
    if typedOnly s && !lang.typed then (g s).map disabled
    else if s == .arrow_function && !lang.typed then (g s).map (excludeChoices genericArrow)
    else if optionalAccess s && !lang.typed then (g s).map (allowPrivate false)
    else g s

def grammar (lang : Language) : Grammar Full.Value := specialize lang Full.grammar

def arrowForm (lang : Language) : Full.Body .arrow_function Full.Node :=
  if lang.typed then Full.arrowFunction else excludeChoices genericArrow Full.arrowFunction

theorem grammar_arrow (lang : Language) : grammar lang .arrow_function = some (arrowForm lang) := by
  cases lang <;> rfl

theorem grammar_optional_suffix (lang : Language) :
    grammar lang .optional_suffix = some (Full.optionalSuffix lang.typed) := by
  cases lang
  · rfl
  · exact congrArg some allowPrivate_suffix

theorem grammar_optional_chain (lang : Language) :
    grammar lang .optional_chain = some (Full.optionalChain lang.typed) := by
  cases lang
  · rfl
  · exact congrArg some allowPrivate_chain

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
  split
  · simp
  split
  · simp
  split <;> simp

theorem specialize_guarded {α : Type} (lang : Language) (d : Ranks) (g : Grammar Out)
    (after : Bool) (a : Form Out r α) :
    guarded d (specialize lang g) after a = guarded d g after a := by
  induction a generalizing after <;> simp only [guarded, specialize_present, *]

theorem advances_exclude {α : Type} (skip : String → Bool) (d : Ranks) (a : Form Out r α) :
    advances d (excludeChoices skip a) = advances d a := by
  induction a <;> try rfl
  case tag => rw [excludeChoices]; split <;> rfl
  case choice => simp only [excludeChoices, advances, *]

theorem guarded_exclude {α : Type} (skip : String → Bool) (d : Ranks) (g : Grammar Out)
    (a : Form Out r α) : guarded d g false (excludeChoices skip a) = guarded d g false a := by
  induction a <;> try rfl
  case tag => rw [excludeChoices]; split <;> rfl
  case choice => simp only [excludeChoices, guarded, *]

theorem specialize_checked (lang : Language) (d : Ranks) (g : Grammar Out) (s : Rule) :
    d.checked (specialize lang g) s = d.checked g s := by
  rw [Ranks.checked, Ranks.checked]
  simp only [specialize_guarded]
  unfold specialize
  cases (typedOnly s && !lang.typed) <;> cases (s == .arrow_function && !lang.typed) <;>
    cases (optionalAccess s && !lang.typed) <;> cases g s <;> try rfl
  all_goals simp [guarded_exclude, advances_exclude, guarded_allowPrivate, advances_allowPrivate]

theorem grammar_checked (lang : Language) (s : Rule) : Full.ranks.checked (grammar lang) s = true :=
  (specialize_checked lang _ _ s).trans (Full.grammar_checked s)

open Initial.Graph

theorem inspect_disabled {α : Type} (body : Form Out r α) :
    inspect none [] (disabled body) = inspect none [] body := by
  simp only [disabled, inspect, bind, Except.bind, pure, Except.pure]
  cases inspect none [] body <;> rfl

theorem inspect_exclude {α : Type} (skip : String → Bool) (a : Form Out r α) :
    inspect none [] (excludeChoices skip a) = inspect none [] a := by
  induction a <;> try rfl
  case tag => rw [excludeChoices]; split <;> first | rfl | exact inspect_disabled _
  case choice => simp only [excludeChoices, inspect, *]

theorem describe_specialize (lang : Language) (g : Grammar Out) (s : Rule) :
    describe (specialize lang g) s = describe g s := by
  cases h : typedOnly s <;> cases ha : (s == .arrow_function) <;> cases ho : optionalAccess s <;>
    cases lang <;> cases hg : g s <;>
      simp [describe, specialize, h, ha, ho, hg, Language.typed, inspect_disabled, inspect_exclude,
        inspect_allowPrivate]

theorem closed_specialize (lang : Language) (g : Grammar Out) (keep : Rule → Bool) :
    closed (specialize lang g) keep = closed g keep := by
  simp only [closed, closedAt, describe_specialize, specialize_present]

theorem grammar_closed (lang : Language) :
    closed (grammar lang) (fun s => (grammar lang s).isSome) = true := by
  simp only [grammar, closed_specialize, specialize_present, Full.grammar_closed]

end Spec.TypeScript.JavaScript
