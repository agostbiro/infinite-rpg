---
name: review-loop
description: Get outside reviews of a pull request from Codex and Fable, check each finding, apply the ones that hold, and repeat until a Codex round has only P3 findings. Use when the user asks for a review or re-review by Codex or Fable, or to run the review loop.
---

# Review loop

Each **round**: the reviewers write findings, you **check** each one against the code, the CI logs or the docs, apply the findings that hold, push, and update the pull request description. The user decides only what the rules below give to them.

## Priorities

The priorities come from Codex. Its `review-agent` skill rates each finding P0, P1, P2 or P3, with its own definitions (`~/.codex/skills/.system/review-agent/SKILL.md`). You never define, change or add a priority, and the prompts give Codex no rating rules. If you think a priority is wrong, say so in the report, and still treat the finding at Codex's priority.

Codex reviews in every round, because it gives the priorities. Fable is a second reviewer when the user asks for it. Fable's findings have no priority: check and apply them like the others, and the next Codex round rates what is left.

The pull request is done when a Codex round has only P3 findings, or none. Until then, run the next round without asking the user.

## The "For human review" section

Every pull request description has a "For human review" section. It lists what a person must check, decide or do, because the proofs, the tests and CI cannot: for example a change to the spec, a trust assumption, a path that has never run, or a setting to change after the merge. Make it **accurate** first, and then **short**:

- Each item is true at the head commit, and it names the file, line or command that the person needs.
- Each item is needed. Remove an item when the code, a test or CI now checks it, and merge items that say the same thing.
- Each item is one or two sentences. Put the reason or the evidence in a link to the README or a log, not in the item.

## Before the first round

1. Find the pull request, its base branch and its head commit (`gh pr view <n> --json baseRefName,headRefName,headRefOid,body`). The working tree must be clean and at the head.
2. Collect the **owner decisions**: choices the user made in this conversation or wrote in the description, such as "pull requests keep the cache". Reviewers must not re-raise them, and you never re-open them.
3. Pick the reviewers: Codex always, and Fable too if the user asks for it, or if it reviewed the last round.
4. If the description has no "For human review" section, write it now, and update the description on GitHub before the reviewers read it.

Done when you have the pull request, the base, the head SHA, the owner decisions, the reviewers, and a "For human review" section in the description.

## A round

1. **Brief.** Save the description to your scratchpad (`pr-body.md`). Write the reviewer prompts from [reviewer-brief.md](reviewer-brief.md): the Codex form, which calls the `review-agent` skill, and the Fable form. For a re-review, add the paths of the earlier review files.
2. **Run the reviewers in parallel, in the background.** Keep the checkout on the head branch until both reviewers finish: they read the working tree. To edit another branch meanwhile, use a separate `git worktree`.
   - Codex: pick the model whose description in `codex debug models` says it is the most capable, unless the user named one. Run `codex exec -m <model> -c model_reasoning_effort="high" -s read-only -o <scratchpad>/codex-review-<round>.md - < <prompt file>`. Use the effort the user names, if any. The prompt starts with `Use $review-agent`: the skill sets `allow_implicit_invocation: false`, so Codex uses it only when the prompt names it. (`/skills` is the menu of the interactive Codex; `codex exec` takes the `$name` form.) `codex review --base` does not accept custom instructions, so use `codex exec`. In the first lines of the run log, check that Codex read `review-agent/SKILL.md`. A round takes about 5 minutes.
   - Fable: an Agent call with `model: "fable"`, `subagent_type: "general-purpose"`, and the Fable prompt. Fable must not edit the checkout. For experiments, it uses its own `git worktree` in its scratch directory, and it never runs two `lake` processes in one checkout.
3. **Check every finding.** Open the file and line, the log, or the document that the finding cites, and confirm the claim yourself. A finding that you cannot confirm is not applied; say so in the report. Keep Codex's priority. Note the effect of each fix on CI time: faster, same, or slower.
4. **Decide.** Apply every confirmed finding, P3 too, and every confirmed Fable finding, except:
   - a finding that makes CI slower: ask the user first, with the measured or estimated cost;
   - a finding that changes `Comparator/Statements.lean`, `comparator.json`, or a definition that a statement uses: ask the user first, because people own the spec (CLAUDE.md);
   - a finding that re-opens an owner decision: decline it, and say so in the report.
5. **Apply.** Edit the files. Keep the project's rules: Simplified Technical English in comments and docs, and the README list of what is trusted. Use the Edit tool for text that contains `rm -rf "$var"`: a safety check blocks such text in a shell command, even inside a heredoc.
6. **Test what you changed.** Use the targets that the Makefile of the head has.
   - Lean code, a Makefile recipe, or a test: run `make ci`, in the background (about 5 to 8 minutes). If the Makefile has no `ci` target, run `make check`, and the test targets that cover the change.
   - A shell script inside a GitHub Actions workflow: parse the file with Python's `yaml`, take out the step's `run:` text, and run it with the inputs of each path (for example push, pull request, empty `before`, and a SHA that cannot be fetched).
   - Comments and docs only: `make -n` on the targets that the change touches.
7. **Commit and push.** The commit message lists the findings that the commit answers. Push only to the branch of this pull request. A fix that belongs in another pull request goes there only after the user says yes.
8. **Update the description.** Pin every line link to the new commit SHA (`blob/<sha>/<file>#L<n>`), because branch links drift when lines move. Update the evidence, and label each measurement, and each local test, with its commit. Then read the "For human review" section again, item by item, against the rules above: correct each item that the round made false, add each item that the round made necessary, and remove each item that the round made unnecessary.
9. **Read CI once** for the new head. If the pull request has no CI run, because its base has no workflow, say so. If CI is still running, say so and end the turn. The app does not wake you on CI results for an unbound pull request, so the user asks for the status. Never poll.

Done when every finding of the round is applied, declined with a reason, or waiting for the user, and the new head is pushed.

## Stop

Stop when a Codex round has no confirmed P0, P1 or P2 finding. There is no fixed number of rounds. Ask the user, and wait, when a finding comes back after two fixes, or when the fix for a finding is one that the rules above give to the user. Then report what is left. Each round's report gives:

- the verdict of each reviewer, and Codex's count of P0, P1, P2 and P3 findings;
- the findings applied, grouped by what they changed;
- the findings declined or not confirmed, and why;
- the questions for the user (CI slower, or the spec);
- the CI state of the new head, and what has never run.
