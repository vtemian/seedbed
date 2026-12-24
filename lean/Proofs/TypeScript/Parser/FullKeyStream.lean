import Proofs.TypeScript.Lexical.Replay
import Proofs.TypeScript.Lexical.StringLiteral
import Proofs.TypeScript.Lexical.TemplateLiteral
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.CheckSourceKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_keys

open Spec.TypeScript

def Spelling.view : Spelling → Full.SourceKey.Spelling
  | .Raw => .raw
  | .Scalar => .scalar
  | .Private => .privateName
  | .Identifier => .identifier
  | .Quoted => .quoted
  | .Template => .template

def Piece.view (src : Slice U8) : Piece → List Nat
  | .Empty => []
  | .One a => [a.val]
  | .Two a b => [a.val, b.val]
  | .Raw s => (specSpan s).bytes (specSource src)

inductive Steps (src : Slice U8) (form : Form) (stop : Usize) : Usize → List Nat → Prop
  | done : Steps src form stop stop []
  | more {pos chunk next rest} :
      refill src form pos stop = ok (some (chunk, next)) →
      pos.val < next.val → next.val ≤ stop.val →
      Steps src form stop next rest →
      Steps src form stop pos (chunk.view src ++ rest)

def Key.Reads (src : Slice U8) (k : Key) (xs : List Nat) : Prop :=
  ∃ rest, Steps src k.form k.stop k.pos rest ∧ xs = k.pending.view src ++ rest

inductive Valid (src : Slice U8) : Option Key → Option (List Nat) → Prop
  | none : Valid src none none
  | some {k xs} (h : k.Reads src xs) : Valid src (some k) (some xs)

theorem piece_spec (src : Slice U8) (u : scanner.string.Utf16Units) :
    ∃ p, piece u = ok p ∧ p.view src = scanner.string.specUnits u := by
  cases u <;> exact ⟨_, rfl, rfl⟩

theorem Steps.quoted {src : Slice U8} {pos stop : Usize} {quote : scanner.string.StringQuote}
    {xs : List Nat} (h : scanner.string.Replays src quote stop pos xs) :
    Steps src (.Quoted quote) stop pos xs := by
  induction h with
  | done => exact .done
  | @more pos u rest hr lo hi _ ih =>
    obtain ⟨chunk, hc, hv⟩ := piece_spec src u.units
    rw [← hv]
    exact .more (by simp only [refill, hr, hc, Std.bind_ok]) lo hi ih

theorem Steps.template {src : Slice U8} {pos stop : Usize} {xs : List Nat}
    (h : scanner.template.Replays src stop pos xs) :
    Steps src .Template stop pos xs := by
  induction h with
  | done => exact .done
  | @more pos v rest hr lo hi _ ih =>
    cases v with
    | Raw s =>
      exact .more (chunk := .Raw s) (next := s.stop)
        (by simp only [refill, hr, Std.bind_ok]) lo hi ih
    | Decoded u =>
      obtain ⟨chunk, hc, hv⟩ := piece_spec src u.units
      rw [scanner.template.valueUnits, ← hv]
      exact .more (next := u.next) (by simp only [refill, hr, hc, Std.bind_ok]) lo hi ih

theorem Steps.base {src : Slice U8} {form : Form} {pos stop : Usize} {xs : List Nat}
    (h : Steps src form stop pos xs) : pos.val ≤ stop.val := by
  cases h with
  | done => exact Nat.le_refl _
  | more _ lo hi _ => exact Nat.le_trans (Nat.le_of_lt lo) hi

end seedbed_typescript.parser.full.check_keys
