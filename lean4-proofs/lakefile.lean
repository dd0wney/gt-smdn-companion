import Lake
open Lake DSL

package GTSMDN where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib GTSMDN where
  globs := #[.submodules `GTSMDN]

-- Supporting definitions and proofs that GTSMDN imports.
lean_lib Euclid where
  globs := #[.submodules `Euclid]

-- Certificates written by scripts/priority_flow/certify.py. Not a default
-- target, so a network that fails the check cannot break the main build.
lean_lib Certify where
  globs := #[.submodules `Certify]
