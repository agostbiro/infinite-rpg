/-!
# The CI canary for an `example`

This file is a test of the proof check, not a part of the game. Its one `example` is false, and
its proof is `sorry`. Lean does not export an `example`, so the kernel replay of `lake check`
cannot see it. Only the argument `-E hasSorry` in lakefile.toml makes the build fail. `make canary`
runs `lake check` here and fails if the build does not fail with the error "declaration uses
`sorry`". A failed canary means that `-E hasSorry` no longer works: for example, a new version of
Lean no longer tags the warning `hasSorry`.
-/

/-- A false statement with no proof. The build must fail, because of `-E hasSorry`. -/
example : 1 = 2 := by
  sorry
