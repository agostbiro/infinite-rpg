/-!
# The CI canary

This file is a test of the proof check, not a part of the game. Its one theorem is false, and its
proof is `sorry`. So `lake check` must reject this project. `make canary` runs `lake check` here
and fails if the check does not reject the `sorry`. A failed canary means that the proof check
in CI is broken: for example, the sandbox did not start, or the check looked at the wrong files.
-/

/-- A false statement with no proof. `lake check` must reject it, because it uses `sorryAx`. -/
theorem canary_false : 1 = 2 := by
  sorry
