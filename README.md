# Infinite RPG

## Overview

A role-playing game (RPG) with AI-generated adventures.

The player types a wish, such as "I love Lord of the Rings, give me an adventure set in the Shire", and an AI dungeon master writes an adventure and a character for it. 
The adventure is a 3D world in the browser: the player walks to a door, a boat, or a person to choose what happens next.
Lean verifies a bunch of [properties](#properties) of the generated adventures to make sure the game is fun and challenging.

During gameplay, the player can ask the AI dungeon master for a change in the adventure, such as replacing their sword with a flamethrower.
Lean checks the changed adventure again, so the AI must keep it consistent and balanced, for example by giving the opponents a water shield.

## Demo

The [demo video](https://youtu.be/gulcJwxCdkI) (4.5 minutes) shows live gameplay: it creates a new adventure, plays it, and swaps the hero's sword for a light sabre.
It also explains what Lean verifies and how.

## Quick Start

Prerequisites: Linux, `make`, `git`, `curl`, and `bwrap` (bubblewrap) that can make user namespaces. `make install` installs Lean, and then builds and checks the proofs inside a `bwrap` sandbox. The sandbox works only on Linux. On Ubuntu 24.04 and later, AppArmor lets only some programs make user namespaces. Use your distribution's `bwrap`, and follow its instructions to let `bwrap` make user namespaces. Upstream fixed advisory GHSA-pxhw-h44j-8pfx in `bwrap` 0.12.0. Check that your `bwrap` has that fix, or a distribution backport of it. To use a `bwrap` that is not on PATH, set `COMPARATOR_BWRAP` to its path. CI builds its own `bwrap` with [scripts/ci/install_bwrap.sh](scripts/ci/install_bwrap.sh). Do not run that script on your own machine. On a machine that restricts user namespaces, it leaves an AppArmor profile in `/etc/apparmor.d/rpg-ci-bwrap`, and that profile gives the permission to any program at the install path. If you ran it, remove the profile: `sudo apparmor_parser -R /etc/apparmor.d/rpg-ci-bwrap`, then `sudo rm /etc/apparmor.d/rpg-ci-bwrap`.

```
make install
export ANTHROPIC_API_KEY=sk-... 
make run
```

This will run the game server. 
Visit [localhost:8080](http://127.0.0.1:8080/) in your browser to play the game.

The built-in adventure, Lafayette at Barren Hill, plays without a key: click its card on the front page.
The Anthropic API key is needed for adventure generation and for changes during play.
Without it, the front page and the "Change the world" panel say that the dungeon master is not connected, and you can play the built-in adventure and the saved adventures.
`make run-fake` runs the game with recorded replies from `tests/fake-api` instead, and never calls the API. It has no recorded wish for now.

## Properties

The built-in adventure passes the first three checks below when Lean builds the game, and the balance test when the server starts.
Every new adventure from a wish and every change during play must pass all four checks.

#### Consistency

We formally specify an abstract game system in Lean based on the [Generic Universal Role Playing System (GURPS).](https://en.wikipedia.org/wiki/GURPS)
GURPS is a well-known and flexible system that allows for a lot of variety in adventures.

Lean verifies each AI-generated adventure against the [spec.](./Rpg/Spec.lean)
For example, every creature and the character must be legal GURPS builds, the character must be able to try every roll, and every fight must be able to end.
This ensures that the gameplay is consistent between adventures without restricting the creativity of the AI dungeon master.

#### No Dead Ends

The adventures are graphs of scenes.
Lean [verifies](./Rpg/Check.lean#L296) that adventures have no dead ends: from every scene, some path of choices leads to an ending.

#### No Short Loops

A path of choices may lead back to a scene that the player already saw, but not too soon.
Lean [proves](./Rpg/EventGraph.lean#L63) that if the check passes, every loop has at least 4 steps, so the player sees at least 3 other scenes before a scene comes back.

#### Balance

A consistent adventure with no dead ends can still be too easy or too hard.
So after verification we play 1200 sample games and run a [statistical test](./Rpg/Probability/StatisticalAdmission.lean#L102) to check that the death rate in the first 6 turns fits a curve where danger rises over time.

Lean [proves](./Rpg/Probability/StatisticalAdmission.lean#L160) that the test is sound: if the sample games act like independent random games, the test accepts an adventure that is off the curve at most 5% of the time.

## Continuous integration

[![CI](https://github.com/agostbiro/infinite-rpg/actions/workflows/ci.yml/badge.svg)](https://github.com/agostbiro/infinite-rpg/actions/workflows/ci.yml)

CI ([.github/workflows/ci.yml](.github/workflows/ci.yml)) runs when a pull request is opened, reopened or gets a new commit, if GitHub can merge it, and on each push to main that starts it. A change of the base branch alone starts no run. A skip instruction, such as `[skip ci]`, also starts no run: in the message of the head commit of a pull request, or in a commit message of a push to main. `make ci` runs the same make targets on your machine, one after the other. CI has four jobs that run in parallel, and a fifth job:

- `proofs` runs `make install`, the path a judge runs: the source checks, then `lake check`. `lake check` builds the default targets (the `Rpg` library and the `rpg` game) in a `bwrap` sandbox, and replays the declarations that they export through the Lean kernel. Then it checks the axioms that each declaration uses. It fails if a declaration uses `sorry` or an axiom other than `propext`, `Quot.sound` and `Classical.choice`, also when the kernel accepts the declaration. Lean does not export an `example`, so `lakefile.toml` gives Lean the argument `-E hasSorry` for the two default targets. Lean then reports the warning "declaration uses `sorry`" as an error, and the build fails. A `#guard_msgs` command that expects the warning can hide it, and `set_option warn.sorry false` stops the warning. An `example` or a `#guard` runs when Lake builds its module. Lake builds a module again when the module or one of its imports changes. So when `proofs` restores a build, a module that Lake does not build again does not run its examples again. In `proofs`, Lake uses the sandbox for dependency resolution, the project build, the export and the kernel replay. The workflow, `scripts/ci/` and the Make recipes run on the runner. Then `lake comparator` checks that the theorems named in `comparator.json` prove the statements in `Comparator/Statements.lean`. The job summary lists the changes to `Comparator/Statements.lean` and `comparator.json`. It compares with the base of the pull request, or with the earlier head of main. It links to the comparison of the two commits on GitHub, which may not show a very large diff, and it gives a `git` command that fetches the two commits and shows the full changes to the two files. A run by hand has no earlier commit, so its summary lists nothing.
- `canary` shows that the check can fail. `lake check` must reject [tests/ci-canary](tests/ci-canary/Canary.lean), a project with one theorem proved by `sorry`. It must also reject the two files of [tests/ci-canary-example](tests/ci-canary-example/Rpg/Canary.lean), each with one `example` proved by `sorry`, in a copy of this project's `lakefile.toml`: `Rpg/Canary.lean` in the `Rpg` library and `Main.lean` as the game. So this job also fails if one of the two targets loses `-E hasSorry`, or if a new version of Lean stops it from working.
- `tests` runs the fast tests (`make tests`): `certify`, `compare-exit-laws`, `cheats`, `validate`, `change-check`, the 3D page tests, two server tests with recorded replies, and the tests of the add-mechanic check script. The server tests run `rpg`, the game. The kernel checks the Lean declarations that `rpg` exports, but not the compiled program. The other programs that these tests run (`certify`, `profile-combat`, `cheats`, `validate` and `change-check`) are built in this job. Lean checks their declarations while it builds them, but `lake check` does not replay them, because they are not default targets. `cheats` is a demo that prints why the checker rejects each cheating Adventure. The proofs that the spec rejects them are `example`s in `Rpg/Adventures/*/NegativeExamples.lean`. Lean checks them while it builds those modules.
- `agree` compares the exact Fight model with the simulator (`make agree`).

The `ci` job passes only if all four pass. CI has no API key, and it never calls the Claude API. Two tests are not in CI yet, because they need a recorded Wish: `tests/live_change_integration.py` ([#15](https://github.com/agostbiro/infinite-rpg/issues/15)) and the browser test ([#16](https://github.com/agostbiro/infinite-rpg/issues/16)).

What a person must review, because CI does not check it:

- Each change to `Comparator/Statements.lean` and `comparator.json` (the theorem names and the permitted axioms). The job summary lists these changes.
- Each change to a definition that a statement uses. Such a change can change what a statement means, and the summary does not show it.
- Each change to `lakefile.toml` (the default targets, the `Rpg.+` glob, and the `-E hasSorry` arguments of `Rpg` and `rpg`), `lake-manifest.json` and `lean-toolchain`. Also each new `lakefile.lean`, because Lake reads it before `lakefile.toml`, and each new `GNUmakefile` or `makefile`, because make reads them before `Makefile`.
- Each new `axiom`, `debug.skipKernelTC`, `maxHeartbeats 0` or `warn.sorry false` in a Lean file, each new `sorry` or `admit` in any Lean file (the `sorry` of each canary and the statement placeholders in `Comparator/Statements.lean` are on purpose), and each use of `implemented_by` or `unsafe` that changes what the code means (CLAUDE.md, section 7). `lake check` reports an axiom only when a declaration uses it, and the source checks of `make check` cover only `Rpg/Adventures`. A `sorry` that Lean never runs, such as the last case of `first | exact True.intro | sorry`, gives no warning. `-E hasSorry` applies only to the default targets, so a `sorry` in another file, such as `Certify.lean`, gives only a warning.
- Lean code that runs while the project builds, such as `#eval`, `run_cmd`, `initialize`, macros and `elab`. In `proofs`, it runs inside the sandbox, but it can write to `.lake`, and the export and `lake comparator` then read `.lake`. In `tests` and `agree`, it runs outside the sandbox.
- Each change to the checks and to what they expect: `.github/workflows/ci.yml`, the `Makefile`, `scripts/ci/`, `tests/`, the Lean test programs (`Certify.lean`, `Validate.lean`, `Cheats.lean`, `ChangeCheck.lean`, `experiments/profile/ProfileCombat.lean` and `.agents/skills/add-mechanic/agree.lean`), `.agents/skills/add-mechanic/scripts/`, and expected results such as `experiments/profile/exit-laws-2d4b8cf/`. For example, `agree` passes when it has no Fight to compare.
- Each change to `Rpg/Adventures/*/NegativeExamples.lean`: it must keep the intended rejection cases. The examples do not cover every rule.
- Each change that removes or weakens a Lean `#guard` or `example`, in any file (for example `Rpg/**/*Tests.lean`, `Rpg/Probability/RuleSetExamples.lean` or `Main.lean`). If a check is removed, CI has nothing to run in its place. Each changed `example` must have a complete proof. A pull request runs its own copy of these files, so it can make `ci` green without the checks.
- Each new workflow file in `.github/workflows/`. GitHub shares the cache between all the workflows that run on a branch or a pull request, so another workflow could save a build with a key that `proofs` then restores.

What CI trusts:

- **A green pull request is not a proof. The run on main is.** On main, `proofs` starts from no build, so the kernel checks a build made from the source, in the sandbox. A run by hand (**Run workflow** on the Actions page, the `workflow_dispatch` event) also starts from no build, so it gives a clean check of the branch or tag that you pick. It works only after `ci.yml` is on main, and only on a branch or tag that has it. **Re-run jobs** on a pull request is a `pull_request` run, so it can restore a build. `proofs` fails if the commit has a `.lake` in it. GitHub does not cancel a run on main when the next commit comes. CI checks the last commit of each push that starts it. The run on main comes after the merge, and it runs the merged workflow, Makefile and scripts. So it is only as good as the review of those files. It also trusts the Lean code that runs while the project builds: that code can write to `.lake` during `lake check`, and `lake comparator` then reads `.lake`. A person must check that each merged commit gets a passing `proofs` run on main. A run can fail, and a push can also start no run, for example when the commit message asks GitHub to skip CI. If the run fails or is missing, the person finds out why, and then fixes or reverts the commit.
- **Where a pull request's build comes from.** The cache key is made from `lean-toolchain`, the root `lakefile.toml` and `lake-manifest.json`, and the `.lean` files of the build that `proofs` saves: `Main.lean`, `Rpg/` and `Comparator/`. On a pull request, GitHub looks for a build in three places, in this order: the builds of that pull request, then of its base branch (only if a workflow saved a build there, for example a run of this CI by hand), then of main. In each place, it first tries the exact key, and then the newest build with the same toolchain. So a build of the pull request with an older key wins over a build of main with the exact key. If GitHub finds no build, `proofs` starts from no build. Lake then builds again the modules whose build inputs changed. `lake check` does not check a restored build against the source. Code in a pull request can run during its build, inside the sandbox. That code can write files that the next run of the pull request reuses.
- **Who can save a build.** In this workflow, only `proofs` has write access to the cache (`cache-mode: write`). After `lake check` and `lake comparator` pass, `proofs` tries to save its build if the lookup did not return the exact key. A workflow file that a person adds could also write to the cache. Before the save, the project's Lean code runs only inside the sandbox, and no compiled program of the project runs in that job. `tests` and `agree` can only read the cache (`cache-mode: read`). `canary` and `ci` have no cache access. main never reads a build from a pull request. GitHub keeps 10 GB of cache for each repository by default. It removes the builds that were used least recently, and it removes a build that no run used for 7 days.
- `tests` and `agree` do not check proofs. They start from a saved build, if there is one, and build what changed outside the sandbox.
- GitHub's `ubuntu-24.04` runner and GitHub's cache service. The actions `actions/checkout` and `actions/cache`, pinned by commit.
- `bwrap` 0.12.0, built from its release with a fixed SHA-256 ([scripts/ci/install_bwrap.sh](scripts/ci/install_bwrap.sh), from Lean's [lean-eval](https://github.com/leanprover/lean-eval)). On the runner, an AppArmor profile lets that binary make user namespaces. The profile names the binary by its path, in a folder that the job throws away. The profile does not restrict the binary in any other way. CI never turns the sandbox off. The Ubuntu packages `meson`, `ninja-build` and `libcap-dev`, and the C compiler that builds `bwrap`, have no fixed version.
- The Lean toolchain, downloaded by elan from the Lean release, and never from a cache. elan does not check a hash of the toolchain that it downloads. `make toolchain` installs the Lean version in `lean-toolchain` if it is not installed yet. On Linux x86-64 and AArch64, if elan is not installed yet, `make toolchain` installs elan `v4.4.0` and checks its SHA-256. On other systems, it runs the installer script of elan `v4.4.0`, which downloads the latest elan. An elan that is already installed is used at any version. The Makefile adds the elan folder at the end of PATH, so a `lake` that is already on PATH runs instead. That `lake` must be the version in `lean-toolchain`.
- `make check` on your machine runs `lake check` and no plain `lake build`, so no plain build runs the project's code before the sandboxed check. `lake check` also builds the game. CI does not run `--paranoid`: the extra kernel nanoda stops with a stack overflow on the full project.

## Limitations

- The server does not run the combat check yet. The check solves each Fight at each starting HP and gives its exact exit law. On Lafayette it takes about 4 to 5 seconds with 14 cores, and 28 seconds on one core ([exact exit laws](docs/exact-exit-laws.md)). A larger Adventure can take longer: one Fight under the size limit took 40 seconds on one core. The server starts the built-in Adventure, Wishes, saved Adventures, and live changes after the balance check only. One exception: a live change during a Fight also checks the paused Fight (`checkContinuation`), before it spends a validation batch and a part of the error allowance. Above a size limit (`SolveBudget`) that check gives up and rejects the change, and the message names the Creatures of the paused Fight and says why it failed (`PausedFightFailure.message`); with Creatures like Lafayette's Grenadiers (ST 11), a Fight with 3 or 4 of them, or with a flamethrower against 2 or more, is above it. On the Fights measured in that note, one check that rejects takes at most about 18 seconds on one core, and one that passes up to about 40 seconds; the Dungeon Master may then revise the counter-rules, and each revision is checked again. The server does not check the same equipment and rules twice, also when a proposal changes only Scenes or the wording or order of the rules: it remembers each check that failed, and reuses the last check that passed. If the last proposal still fails the check, the change ends with a message that says the paused Fight could not be checked. `make certify` runs the combat check on Lafayette by hand. The theorem `admitted_combats` is about Adventures that passed it.
- Cancel and the live-change time limit prevent a late change from being installed, but they do not stop a check of a paused Fight already running inside Lean. Such workers can keep using CPU and memory after cancellation, and another request can start additional work. The three-minute limit is not a computation or resource limit.
- No Dead Ends ignores dice, so the character can still die before reaching an ending.
- The combat check (`make certify`) proves probability-one termination under fair independent dice and the uniform combat policy, with a finite horizon for every positive failure allowance. It does not guarantee victory or termination under every player strategy.
- Each proof is about one character, so the same adventure can fail for another character.
- The balance test plays with a model player who picks choices and maneuvers at random, not like a real player.
- The 5% bound assumes that the seeded random generator acts like fair dice, and this is not proved.
- A wish gets at most five attempts, including Retry, and each try runs the full 5% test. Under the sampling assumptions, a union bound gives at most 25% false acceptance per wish. Starting a new wish starts a new limit. Changes during play share one 5% budget, and Lean [proves](./Rpg/Probability/Retry.lean#L59) this bound.
- A saved adventure skips the balance test on load if its cached verdict file says it passed, so an edited verdict file can skip the test.
- Live adventures trust that the compiled checker gives the same answer as the checker in the proofs.
- The combat certificate (`CertifiedFight`) is checked against a fast round (`fastProcess` and the definitions in `Rpg/Probability/FastCombat.lean`), and uses `Std.HashMap` and parallel tasks. The theorems are still about the spec round (`combatProcess`), because `fastRound_expect` proves the two have the same odds. For the theorems that take a certificate as a premise, they decide only which certificates exist. The graph (`adventureGraph`) gives a `stalled` edge to a Fight that fails this check (`checkedCombat`). There the solver has no budget, so the odds that the balance theorems are about do not depend on the budget. This puts the solver (`solveFight` and everything it calls, such as `planRounds`, `batchesBy`, `keepReachable`, `groupAnswers`, `solveGroup`, `attackBounds` and `roundSizeBound`) and the checker (`CombatWitness.check`, `fastProcess` and the definitions in `FastCombat.lean`) inside the definition of those odds, so a reviewer of `BalancedAt` should read them too. Five Comparator statements read `checkedCombat`: `balanced`, `live_change_balanced`, `retry_balanced`, `live_change_from_start` and `generated_graph_valid`. Their text did not change. The meaning of the first three did: a Fight that the old solver gave `stalled` can now get its real law. The other two hold for any result of `checkedCombat`. With Creatures like Lafayette's Grenadiers (ST 11), `certify` rejects a Fight against 3 of them with ST 7 or more, against 2 with ST 17 or more, or against 2 when Lafayette has a flamethrower, and gives it no exit law. These limits were measured on these Fights only, and no general bound is known. The Wish prompt asks for 1 to 3 Creatures per Fight.
- The rules were typed in by hand from GURPS Lite, and a person must check them against the book.
- Combat certificates check normalized outcome equations against the shared fight engine. Human review is still needed to compare that engine with the intended GURPS rules.
- The server, the view, and the AI prompt code have no proofs.
- The game covers only part of GURPS Lite: there are no items, no parry, no spells, and creatures always attack.
