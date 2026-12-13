/-!
# The CI canary for an `example` in the `Rpg` library

This file is a test of the proof check, not a part of the game. `make canary` copies the root
`lakefile.toml`, `lake-manifest.json` and `lean-toolchain` into a new folder, with this file at
`Rpg/Canary.lean` and `Main.lean` next to it. Then it runs `lake check` there. Lean does not export
an `example`, so the kernel replay cannot see this one. Only the `-E hasSorry` argument of the
`Rpg` library in the root `lakefile.toml` makes its build fail.
-/

/-- A false statement with no proof. The build of `Rpg` must fail, because of `-E hasSorry`. -/
example : 1 = 2 := by
  sorry
