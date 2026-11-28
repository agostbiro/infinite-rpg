# Reviewer brief

Fill in the parts in angle brackets. Keep the section about owner decisions, also when it is empty.

## First round

```text
You are reviewing a pull request. Do not edit any file; only read and run read-only commands.

<One or two sentences: what the pull request does.> The branch in this checkout is the head. See the changes with:
  git diff origin/<base>...HEAD
  git log --oneline origin/<base>..HEAD
Review the changes for correctness bugs, holes in the trust model, and false or overstated claims.

Also review the pull request description, in the file <scratchpad>/pr-body.md. Every claim in it must match the code and be true. Its "For human review" list must name everything that a person must check and that the proofs and tests cannot check. Project rules are in CLAUDE.md and RULES.md: comments and docs must be in Simplified Technical English, and the README must list what is trusted.

Decisions the owner has made, which you must not ask to change (but the docs must state them plainly):
- <decision>

Only report a finding as must-fix if it is a real bug, a real hole in the trust model, or a claim that is false. Put wording that is true but could be tighter under nice-to-have.

Facts you may need: <CI runs with their commit, time and result; which paths have never run; local tests at the head>. Do not run `lake` builds: a full build takes many minutes.

Report: a verdict at the top (APPROVE, APPROVE WITH CHANGES, or REJECT), then the findings, most important first. For each finding give: severity (must-fix or nice-to-have), file:line, the problem, the evidence, the concrete fix, and whether the fix makes CI wall time faster, the same, or slower.
```

## Re-review

Use the first-round text, with these changes:

- Replace the first line with: `You are re-reviewing a pull request. Do not edit any file; only read and run read-only commands.`
- After the `git log` line, add: `The newest commit (git show HEAD) answers your earlier review. Your earlier reviews are in <paths, oldest first>.`
- Replace the task with three tasks:

```text
Do three things:
1. For each finding of your last review, say whether the newest commit and the description fix it: FIXED, PARTLY FIXED, or NOT FIXED, with evidence.
2. Look for new problems that the newest commit brought in: correctness bugs, holes in the trust model, and false or overstated claims in the code comments, the README and the description.
3. Check that every claim in the description matches the code and the CI logs.
```

- In the report line, add the status of each earlier finding before the new findings.
