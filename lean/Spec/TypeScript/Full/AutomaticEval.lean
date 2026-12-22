import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

theorem run_automatic {src : Source} {ctx : Context} {pos : Nat} {t : Token}
    (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t) :
    run grammar src (d + 1) .automatic_semicolon ctx pos =
      match insertion .statement t with
      | some .eof =>
        .hit (.inserted pos .eof) pos ⟨[], [⟨.automatic_semicolon, "eof", pos, pos⟩]⟩
      | some .closeBrace =>
        .hit (.inserted pos .closeBrace) pos ⟨[], [⟨.automatic_semicolon, "close_brace", pos, pos⟩]⟩
      | some .lineBreak =>
        .hit (.inserted pos .lineBreak) pos ⟨[], [⟨.automatic_semicolon, "line_break", pos, pos⟩]⟩
      | _ => .fail .miss := by
  change eval src (run grammar src d) ctx pos automaticSemicolon = _
  rcases hi : insertion .statement t with _ | (_ | _ | _ | _)
  all_goals
    simp only [automaticSemicolon, inserted, eval, hs, hi]
    rfl

theorem run_automatic_error {src : Source} {ctx : Context} {pos : Nat} {err : Diagnostic}
    (d : Nat) (hs : scan src pos .normal ctx.mode = .error err) :
    run grammar src (d + 1) .automatic_semicolon ctx pos = .fail (.lexical err) := by
  change eval src (run grammar src d) ctx pos automaticSemicolon = _
  simp only [automaticSemicolon, inserted, eval, hs]
  rfl

end Spec.TypeScript.Full
