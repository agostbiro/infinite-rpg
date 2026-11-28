---
name: review-loop
description: Get outside reviews of a pull request from Codex and Fable, check each finding, apply the ones that hold, and repeat until a round has no must-fix. Use when the user asks for a review or re-review by Codex or Fable, or to run the review loop.
---

# Review loop

Each **round**: the reviewers write findings, you **check** each one against the code, the CI logs or the docs, apply the findings that hold, push, and update the pull request description. The user decides only what the rules below give to them.

## Before the first round

1. Find the pull request, its base branch and its head commit (`gh pr view <n> --json baseRefName,headRefName,headRefOid,body`). The working tree must be clean and at the head.
2. Collect the **owner decisions**: choices the user made in this conversation or wrote in the description, such as "pull requests keep the cache". Reviewers must not re-raise them, and you never re-open them.
3. Pick the reviewers: the ones the user names (Codex, Fable, or both), else the ones of the last round. If neither is known, ask.

Done when you have the pull request, the base, the head SHA, the owner decisions, and the reviewers.

## A round

1. **Brief.** Save the description to your scratchpad (`pr-body.md`). Write the reviewer prompt from [reviewer-brief.md](reviewer-brief.md): the first-round form, or the re-review form with the paths of the earlier review files.
2. **Run the reviewers in parallel, in the background.**
   - Codex: pick the model whose description in `codex debug models` says it is the most capable, unless the user named one. Run `codex exec -m <model> -c model_reasoning_effort="high" -s read-only -o <scratchpad>/codex-review-<round>.md - < <prompt file>`. Use the effort the user names, if any. `codex review --base` does not accept a custom prompt, so use `codex exec`. A round takes about 5 minutes.
   - Fable: an Agent call with `model: "fable"`, `subagent_type: "general-purpose"`, and the same prompt. Fable must not edit the checkout. For experiments, it uses its own `git worktree` in its scratch directory, and it never runs two `lake` processes in one checkout.
3. **Check every finding.** Open the file and line, the log, or the document that the finding cites, and confirm the claim yourself. A finding that you cannot confirm is not applied; say so in the report. Classify each confirmed finding:
   - **must-fix**: a real bug, a real hole in the trust model, or a claim that is false.
   - **nice-to-have**: true wording that could be tighter, or a small improvement.
   - **CI time**: faster, same, or slower.
4. **Decide.** Apply every confirmed finding, nice-to-haves too, except:
   - a finding that makes CI slower: ask the user first, with the measured or estimated cost;
   - a finding that changes `Comparator/Statements.lean`, `comparator.json`, or a definition that a statement uses: ask the user first, because people own the spec (CLAUDE.md);
   - a finding that re-opens an owner decision: decline it, and say so in the report.
5. **Apply.** Edit the files. Keep the project's rules: Simplified Technical English in comments and docs, and the README list of what is trusted. Use the Edit tool for text that contains `rm -rf "$var"`: a safety check blocks such text in a shell command, even inside a heredoc.
6. **Test what you changed.** Use the targets that the Makefile of the head has.
   - Lean code, a Makefile recipe, or a test: run `make ci`, in the background (about 5 to 8 minutes). If the Makefile has no `ci` target, run `make check`, and the test targets that cover the change.
   - A shell script inside a GitHub Actions workflow: parse the file with Python's `yaml`, take out the step's `run:` text, and run it with the inputs of each path (for example push, pull request, empty `before`, and a SHA that cannot be fetched).
   - Comments and docs only: `make -n` on the targets that the change touches.
7. **Commit and push.** The commit message lists the findings that the commit answers. Push only to the branch of this pull request. A fix that belongs in another pull request goes there only after the user says yes.
8. **Update the description.** Pin every line link to the new commit SHA (`blob/<sha>/<file>#L<n>`), because branch links drift when lines move. Update the evidence, and the "For human review" list. Label each measurement with its commit.
9. **Read CI once** for the new head. If the pull request has no CI run, because its base has no workflow, say so. If CI is still running, say so and end the turn. The app does not wake you on CI results for an unbound pull request, so the user asks for the status. Never poll.

Done when every finding of the round is applied, declined with a reason, or waiting for the user, and the new head is pushed.

## Stop

Stop when a round ends with no must-fix, or after three rounds. Then report what is left. Each round's report gives:

- the verdict of each reviewer;
- the findings applied, grouped by what they changed;
- the findings declined or not confirmed, and why;
- the questions for the user (CI slower, or the spec);
- the CI state of the new head, and what has never run.
