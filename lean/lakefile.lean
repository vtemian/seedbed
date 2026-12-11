import Lake
open Lake DSL

require aeneas from "../.tools/aeneas/backends/lean"

package «seedbed» {}

@[default_target] lean_lib SeedbedPython where
  globs := #[.submodules `SeedbedPython]

@[default_target] lean_lib Proofs where
  globs := #[.submodules `Proofs]

@[default_target] lean_lib Spec where
  globs := #[.submodules `Spec]
