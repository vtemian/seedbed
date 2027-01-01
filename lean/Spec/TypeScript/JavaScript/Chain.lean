import Spec.TypeScript.Full.Rules.Chain
import Spec.TypeScript.Graph
import Spec.TypeScript.Rank

namespace Spec.TypeScript.JavaScript

open Initial (Grammar Form Ranks advances guarded)

variable {Out : Rule → Type} {r : Rule}

def allowPrivate (property : Bool) : {α : Type} → Form Out r α → Form Out r α
  | _, .choice a b => .choice (allowPrivate property a) (allowPrivate property b)
  | _, .seq a b => .seq (allowPrivate property a) (allowPrivate property b)
  | _, .map f a => .map f (allowPrivate property a)
  | _, .many a => .many (allowPrivate property a)
  | _, .tag label a => .tag label (allowPrivate (label.val == "property") a)
  | _, .validate issue a => .validate (if property then fun _ _ => none else issue) a
  | _, a => a

theorem allowPrivate_suffix :
    allowPrivate false (Full.optionalSuffix true) = Full.optionalSuffix false := by rfl

theorem allowPrivate_chain :
    allowPrivate false (Full.optionalChain true) = Full.optionalChain false := by rfl

open Initial in
theorem property_hit {src : Source} {call : Call Full.Value} {ctx : Context} {pos stop : Nat}
    {t : Token} {n : Full.Node} {tr : Derivation} (first : Bool)
    (hs : scan src pos .normal ctx.mode = .ok t) (word : Full.propertyWord t = true)
    (hit : call .property_access ctx pos = .hit n stop tr) :
    eval src call ctx pos (Full.chainProperty (r := r) first false) = .hit (.property n) stop tr := by
  cases first <;> simp [Full.chainProperty, Full.requiredProperty, eval, hs, word, hit, Derivation.append]

theorem advances_allowPrivate {α : Type} (d : Ranks) (property : Bool) (a : Form Out r α) :
    advances d (allowPrivate property a) = advances d a := by
  induction a generalizing property <;> try rfl
  all_goals simp only [allowPrivate, advances, *]

theorem guarded_allowPrivate {α : Type} (d : Ranks) (g : Grammar Out)
    (after property : Bool) (a : Form Out r α) :
    guarded d g after (allowPrivate property a) = guarded d g after a := by
  induction a generalizing after property <;> try rfl
  all_goals simp only [allowPrivate, guarded, advances_allowPrivate, *]

open Initial.Graph

theorem inspect_allowPrivate {α : Type} (owner : Option (Alternative r)) (path : List Step)
    (property : Bool) (a : Form Out r α) :
    inspect owner path (allowPrivate property a) = inspect owner path a := by
  induction a generalizing owner path property <;> try rfl
  all_goals simp only [allowPrivate, inspect, *]

end Spec.TypeScript.JavaScript
