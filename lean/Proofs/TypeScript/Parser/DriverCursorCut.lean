import Proofs.TypeScript.Parser.DriverTypeCursor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

namespace dispatch

variable {src : Source} {pos start stop : Nat} {s t : full.Parser}

theorem CursorValue.weaken {x : Value} {v : Full.Node} (le : pos ≤ start)
    (h : CursorValue src start t x v stop) : CursorValue src pos t x v stop := by
  rcases h with node | ⟨rel, lo, hi⟩
  · exact Or.inl node
  · exact Or.inr ⟨rel, le.trans lo, hi⟩

theorem StagePost.weaken_cursor {r : driver.Reply} {a : Initial.Reply Full.Node}
    (le : pos ≤ start) (h : StagePost (CursorValue src start) s r t a) :
    StagePost (CursorValue src pos) s r t a := by
  obtain ⟨ext, result⟩ := h
  refine ⟨ext, ?_⟩
  cases r with
  | Err err => cases err <;> exact result
  | Ok x =>
    obtain ⟨v, finish, tr, hit, rel, tokens⟩ := result
    exact ⟨v, finish, tr, hit, CursorValue.weaken le rel, tokens⟩

end dispatch

namespace driver

variable {src : reader.Input} {pos start d : Nat} {s t : full.Parser}
  {q : full.Request} {k : rule.Rule} {a : Initial.Reply Full.Node} {next : Step}

theorem Delivers.weaken_cursor (le : pos ≤ start)
    (h : Delivers src d (cursorPost src start s a) next t) :
    Delivers src d (cursorPost src pos s a) next t :=
  h.mono fun _ _ result => dispatch.StagePost.weaken_cursor le result

theorem Delivers.cursor_cut (le : pos ≤ q.pos.val) (first : Initial.Derivation)
    (h : s.log.Valid) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (started : enter src t q k ⦃ next u => Delivers src q.depth.val
      (cursorPost src q.pos.val t a) next u ⦄) :
    Delivers src (q.depth.val + 1)
      (cursorPost src pos s (Initial.prependReply first (Initial.cutReply q.pos.val a)))
      (.Call k q (.Cut s.log.live q.pos)) t :=
  Delivers.weaken_cursor le (Delivers.cut first h ext ht started)

end driver

end seedbed_typescript.parser
