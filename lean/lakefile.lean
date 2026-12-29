import Lake
open Lake DSL

require aeneas from "../.tools/aeneas/backends/lean"

package «seedbed» {}

@[default_target] lean_lib SeedbedPython where
  globs := #[.submodules `SeedbedPython]

@[default_target] lean_lib SeedbedTypeScript where
  globs := #[.submodules `SeedbedTypeScript]

@[default_target] lean_lib SeedbedCSS where
  globs := #[.submodules `SeedbedCSS]

@[default_target] lean_lib SeedbedRust where
  globs := #[.submodules `SeedbedRust]

@[default_target] lean_lib SeedbedPHP where
  globs := #[.submodules `SeedbedPHP]

@[default_target] lean_lib Proofs where
  globs := #[.submodules `Proofs]
  leanOptions := #[⟨`maxRecDepth, (1024 : Nat)⟩]

@[default_target] lean_lib Spec where
  globs := #[.submodules `Spec]
