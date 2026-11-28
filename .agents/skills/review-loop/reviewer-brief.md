# Reviewer brief

Fill in the parts in angle brackets. Keep the line about owner decisions, also when it has no decisions.

## Codex

The first line calls Codex's `review-agent` skill. That skill already reads the diff from the merge base, checks each finding against the code, and rates it P0 to P3. The custom instructions add what the skill does not cover.

```text
Use $review-agent to review the changes on this branch against the base branch origin/<base> (a base-branch review). <One or two sentences: what the pull request does.>

Custom review instructions:
- Also review the pull request description, in the file <scratchpad>/pr-body.md. A claim in it, in the README or in a code comment that is false counts as a defect. The description must have a "For human review" section: what a person must check, decide or do, because the proofs, the tests and CI cannot. Each item must be true at HEAD and needed, and each item must be as short as it can be. A false or missing item is P2. An item that is not needed, or that is longer than it must be, is P3.
- Project rules are in CLAUDE.md and RULES.md: comments and docs must be in Simplified Technical English, and the README must list what is trusted.
- Decisions the owner has made, which are intentional behaviour and not findings (but the docs must state them plainly): <decisions>.
- The owner accepts the pull request if there is no P0, P1 or P2 finding. Use P3 for wording that is true but could be tighter.
- For each finding, also say whether its fix makes CI wall time faster, the same, or slower.

Facts you may need: <CI runs with their commit, time and result; which paths have never run; local tests with their commit>. Do not run `lake` builds: a full build takes many minutes.
```

For a re-review, add this item to the custom instructions:

```text
- Your earlier reviews of this branch are in <paths, oldest first>. The newest commit (git show HEAD) answers the last one. Report a finding again only if it is still a defect at HEAD.
```

## Fable

Fable has no `review-agent` skill, so its prompt says the method and the priorities in full.

```text
You are reviewing a pull request. Do not edit any file in the checkout <path>. For experiments, use your own `git worktree` in your scratch directory, and never run two `lake` processes in one checkout.

<One or two sentences: what the pull request does.> See the changes with:
  git diff $(git merge-base HEAD origin/<base>)
  git log --oneline origin/<base>..HEAD
Look for correctness bugs, holes in the trust model, and false or overstated claims. Check each finding against the code before you report it.

Also review the pull request description, in the file <scratchpad>/pr-body.md. Every claim in it must match the code and be true. It must have a "For human review" section: what a person must check, decide or do, because the proofs, the tests and CI cannot. Each item must be true at HEAD and needed, and each item must be as short as it can be. A false or missing item is P2. An item that is not needed, or that is longer than it must be, is P3. Project rules are in CLAUDE.md and RULES.md: comments and docs must be in Simplified Technical English, and the README must list what is trusted.

Decisions the owner has made, which you must not ask to change (but the docs must state them plainly): <decisions>.

Rate each finding:
- P0: a release blocker or a critical failure.
- P1: a real bug, or a hole in the trust model that the docs do not state.
- P2: an ordinary defect, such as a claim that is false.
- P3: a low-impact issue, such as true wording that could be tighter.
The owner accepts the pull request if there is no P0, P1 or P2 finding.

Facts you may need: <the same facts as for Codex>.

Report (under about 800 words): a verdict at the top (APPROVE, APPROVE WITH CHANGES, or REJECT) and the count of P0, P1, P2 and P3 findings. Then the findings, P0 first. For each: priority, file:line, the problem, the evidence, the concrete fix, and whether the fix makes CI wall time faster, the same, or slower.
```

For a re-review, add: `Your earlier reviews are in <paths, oldest first>. The newest commit answers the last one. For each of its findings, say FIXED, PARTLY FIXED or NOT FIXED, with evidence, before the new findings.`
