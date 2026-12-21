import Proofs.TypeScript.Parser.ExpressionStatement
import Proofs.TypeScript.Parser.IfStatement
import Proofs.TypeScript.Parser.Variable
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem Post.tagged {A B : Type} {m : Computation A} {c : Bool} {last : A → Nat}
    {rel : Parser → A → B → Prop} {s : Parser} {ans : Reply B}
    {owner : Rule} {label : String} {pos : Nat}
    (hm : m ⦃ r out => Post c last rel s r out ans ⦄) :
    m ⦃ r out => Post c last rel s r out (markReply owner label pos ans) ⦄ := by
  apply WP.spec_mono hm
  rintro ⟨_, _⟩ hp
  exact hp.mark owner label pos

namespace statement

private theorem statement_step (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : ∀ d : Usize, depth.val = d.val + 1 →
      NodeSpec parse_statement (fun call => call .statement) src d) :
    parse_statement src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .statement (.root (specMode s.mode)) pos.val) ⦄ := by
  unfold parse_statement
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_statement]
    apply Post.choice (Post.tagged («variable».parse_variable_statement_spec src s pos d h h32))
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t ht vt _
    rw [← ht]
    apply Post.choice (Post.tagged (conditional_spec src t pos d vt h32 (ih d he)))
    · intro r u hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro u hu vu _
    rw [← hu]
    exact Post.tagged (expression_statement_spec src u pos d vu h32)

theorem parse_statement_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_statement src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .statement (.root (specMode s.mode)) pos.val) ⦄ := by
  apply statement_step src s pos depth h h32
  intro d he t q ht
  exact parse_statement_spec src t q d ht h32
termination_by depth.val
decreasing_by scalar_tac

end statement

end seedbed_typescript.parser
