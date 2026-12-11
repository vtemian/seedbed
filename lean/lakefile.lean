import Lake
open Lake DSL

require aeneas from "../.tools/aeneas/backends/lean"

package «seedbed» {}

@[default_target] lean_lib SeedbedPython where
  globs := #[.submodules `SeedbedPython]
