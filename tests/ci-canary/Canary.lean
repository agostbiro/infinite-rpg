/-!
# The CI canary

This file is a test of the proof check, not a part of the game. Its one theorem is false, and its
proof is `sorry`. So `lake check` must reject this project. `make canary` runs `lake check` here,
and fails unless `lake check` exits with code 1 and the message "Axiom 'sorryAx' is not permitted".
So the canary fails, for example, if the sandbox does not start, if the check looks at the wrong
files, or if Lake changes that message.
-/

/-- A false statement with no proof. `lake check` must reject it, because it uses `sorryAx`. -/
theorem canary_false : 1 = 2 := by
  sorry
