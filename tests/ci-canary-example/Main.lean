/-!
# The CI canary for an `example` in the game

This file is a test of the proof check, not a part of the game. `make canary` uses it as the root
module of the `rpg` game, with the root `lakefile.toml` (see `Rpg/Canary.lean`). Only the
`-E hasSorry` argument of `rpg` in the root `lakefile.toml` makes its build fail.
-/

/-- A false statement with no proof. The build of `rpg` must fail, because of `-E hasSorry`. -/
example : 1 = 2 := by
  sorry

/-- The game needs a `main` function. -/
def main : IO Unit := pure ()
