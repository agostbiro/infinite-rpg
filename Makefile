.PHONY: install toolchain run run-fake build check check-rules cheats validate certify compare-exit-laws comparator agree test-spatial test-browser canary tests ci

# In one run of make, run the targets one at a time, also with `make -j`. Two `lake` processes must
# not run in one checkout at the same time. This line cannot stop two separate runs of make.
.NOTPARALLEL:

# With CDPATH set, `cd` prints the folder, and the recipes that read the output of `cd` would read
# that path too. So the recipes run with no CDPATH.
unexport CDPATH

# The port of the game server: make run PORT=9000
PORT ?= 8080
# The IPv4 address the game server listens on. The default lets only this machine connect.
# To play from the host of a VM (virtual machine), use the VM's address: make run HOST=10.211.55.6
HOST ?= 127.0.0.1

# elan installs `elan`, `lean` and `lake` in $ELAN_HOME/bin, or in ~/.elan/bin when ELAN_HOME is
# not set. It adds that folder to the PATH of new shells only, so add it here too: then
# `make install` works in the shell that runs it. The folder goes at the end of PATH, so a `lake`
# that is already on PATH comes first.
export PATH := $(PATH):$(or $(ELAN_HOME),$(HOME)/.elan)/bin

# The elan release that `make toolchain` installs, and the SHA-256 of its Linux downloads.
ELAN_VERSION = v4.4.0
ELAN_SHA256_x86_64 = 0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2
ELAN_SHA256_aarch64 = 45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f

# Install the Lean toolchain named in lean-toolchain, then check the proofs and build the game.
install: toolchain
	$(MAKE) check

# Install elan, if it is not installed, and the Lean toolchain named in lean-toolchain, if it is not
# installed. On Linux x86-64 and AArch64, this downloads the elan release $(ELAN_VERSION) and checks
# its SHA-256. On other systems, it runs the installer script of that release, which downloads the
# latest elan. An elan that is already installed is used as it is, at any version.
toolchain:
	@if ! command -v elan >/dev/null; then \
	  tmp=$$(mktemp -d) || exit 1; \
	  trap 'rm -rf -- "$$tmp"' EXIT; trap 'exit 130' HUP INT TERM; \
	  case "$$(uname -s)-$$(uname -m)" in \
	    Linux-x86_64) arch=x86_64; sum=$(ELAN_SHA256_x86_64);; \
	    Linux-aarch64) arch=aarch64; sum=$(ELAN_SHA256_aarch64);; \
	    *) arch=;; \
	  esac; \
	  if [ -n "$$arch" ]; then \
	    curl -sSfL -o "$$tmp/elan.tar.gz" https://github.com/leanprover/elan/releases/download/$(ELAN_VERSION)/elan-$$arch-unknown-linux-gnu.tar.gz && \
	    echo "$$sum  $$tmp/elan.tar.gz" | sha256sum --check --quiet && \
	    tar -xzf "$$tmp/elan.tar.gz" -C "$$tmp" && \
	    "$$tmp/elan-init" -y --default-toolchain none; \
	  else \
	    curl -sSfL -o "$$tmp/elan-init.sh" https://raw.githubusercontent.com/leanprover/elan/$(ELAN_VERSION)/elan-init.sh && \
	    sh "$$tmp/elan-init.sh" -y --default-toolchain none; \
	  fi; \
	fi
	elan toolchain install $$(cat lean-toolchain)

# Build, start the game server on $(HOST), and open the page in the browser. Ctrl-C stops it.
# Set ANTHROPIC_API_KEY to let the Player ask the DM for an Adventure with a Wish, or for a rule
# change during play.
# Pass a seed to replay the first game with the same dice: make run SEED=7
run: build
	@URL=http://$(HOST):$(PORT)/; \
	echo "Open $$URL in your browser."; \
	( sleep 1; (command -v xdg-open >/dev/null && xdg-open $$URL) || (command -v open >/dev/null && open $$URL) || true ) >/dev/null 2>&1 & \
	exec .lake/build/bin/rpg --host $(HOST) --port $(PORT) $(if $(SEED),--seed $(SEED),)

# Test hook: run the game with recorded API replies from tests/fake-api instead of the Claude API.
# No API key is needed. There is no recorded Wish now, so a Wish fails with "no recorded reply"
# (docs/follow-ups.md). The saved Adventures can be played.
run-fake: build
	@echo "TEST MODE: Wishes use recorded replies from tests/fake-api."
	RPG_FAKE_API=tests/fake-api .lake/build/bin/rpg --host $(HOST) --port $(PORT) $(if $(SEED),--seed $(SEED),)

build:
	lake build

# Words that can make compiled code differ from what the proofs are about.
# The DM may not use them in Adventure or Character files.
# `@[` and `attribute [` catch every attribute, such as `@[implemented_by]`.
FORBIDDEN = \b(implemented_by|extern|unsafe|initialize|builtin_initialize|macro|macro_rules|syntax|elab|set_option)\b|@\[|attribute *\[

# Fail if a DM file uses a forbidden word or changes the rules. Then `lake check` builds the
# default targets (the `Rpg` library and the `rpg` game) in the sandbox, and replays the
# declarations that they export through the Lean kernel. Then it checks the axioms that each
# declaration uses. `lake check` fails if a declaration uses `sorry` or an axiom other than
# `propext`, `Quot.sound` and `Classical.choice`, also when the kernel accepts it. An `example` or a
# `#guard` runs when Lake builds its module. Lake builds a module again when the module or one of
# its imports changes. The source checks come first because they are fast, and the replay takes
# more than a minute.
# Lean does not export an `example`, so the replay cannot see a `sorry` in one. So lakefile.toml
# gives Lean the argument `-E hasSorry` for the two default targets. Lean then reports the warning
# "declaration uses `sorry`" as an error, and the build fails. Lake builds a module again when its
# arguments change, so a build that was made without the argument cannot hide that error.
# There is no plain `lake build` here. Lean code can run programs while it builds. A plain build
# before `lake check` would run the project's code outside the sandbox, and `lake check` would
# then reuse what that build wrote. `lake check`
# also builds the game, so `make run` has nothing left to build.
check:
	@if grep -rnE '$(FORBIDDEN)' Rpg/Adventures; then \
	  echo "error: a forbidden word is used above"; exit 1; fi
	@$(MAKE) --no-print-directory check-rules
	lake check

# People own the rules files of each Adventure. A DM may not change them.
# During play, the DM can propose a live change: equipment, combat effects, and new or replaced
# Scenes that are not visited yet. The core rules stay the same. The server installs a change only
# after the checker and the balance check pass (docs/adr/0005-live-rule-changes.md).
# Each Rules.lean under Rpg/Adventures may only say `def rules : RuleSet := {}` (the default rules),
# unless a person puts its path on RULES_ALLOW. No other Adventure file may name `RuleSet` or
# change a rules value with `{ ... with ... }`.
RULES_ALLOW ?=
RULES_LINE = ^(import Rpg\.RuleSet|namespace Rpg\.[A-Za-z]+|end Rpg\.[A-Za-z]+|def rules : RuleSet := \{\}|/--.*-/)?$$
check-rules:
	@bad=0; for f in $$(find Rpg/Adventures -name Rules.lean); do \
	  case " $(RULES_ALLOW) " in *" $$f "*) continue;; esac; \
	  if grep -nvE '$(RULES_LINE)' $$f; then echo "error: $$f changes the rules (see check-rules in the Makefile)"; bad=1; fi; \
	done; \
	if grep -rnE 'RuleSet|rules with' Rpg/Adventures --include=*.lean | grep -v '/Rules.lean:'; then \
	  echo "error: an Adventure file names RuleSet or changes a rules value"; bad=1; fi; \
	exit $$bad

# Test the parts of the 3D page that have no browser in them: the objects for the inputs, the walk,
# and the playback of Reports. This needs only Node.js.
test-spatial:
	node --test tests/*.test.js

# The port of the test server for the browser test. It is not PORT, so the test never talks to a
# game that a Player has open.
TEST_PORT ?= 8093

# Play a Wish in a real browser (Playwright), with the recorded replies in tests/fake-api.
# Run `npm ci` first. Playwright uses its own browser files; it does not download anything else.
test-browser: build
	TEST_PORT=$(TEST_PORT) npx playwright test

# Show the checker rejecting the cheating Adventures.
cheats:
	lake exe cheats

# Run the balance check on the built-in Adventure (Lafayette at Barren Hill), and print each row
# with its interval and range. It uses the fixed validation seed. To try another seed:
# make validate SEED=7
validate:
	lake exe validate $(if $(SEED),--seed $(SEED),)

# Run the combat check on the built-in Adventure: each Fight must end with probability one, at
# each starting HP. It also prints the exact exit law of each Fight at full HP. It takes about 5
# seconds on Lafayette with 14 cores (docs/exact-exit-laws.md). The server does not run it yet.
# It builds the value that `admitted_combats` and the exit-law statements are about.
certify:
	lake exe certify

# Compute the exit law of each Fight of Lafayette at each entry HP, and compare them, weight for
# weight, with the exit laws of the old solver (experiments/profile/exit-laws-2d4b8cf).
compare-exit-laws:
	lake exe profile-combat --compare

# Check that the main theorems in Comparator/Proofs.lean prove the statements in
# Comparator/Statements.lean, pass the kernel, and use only the standard axioms (see comparator.json).
comparator:
	lake comparator

# Compare the exact Fight model with the simulator on the Fights of the test Adventure. This takes
# minutes.
agree:
	lake exe agree

# Show that the proof check can fail. tests/ci-canary is a small project with one theorem proved by
# `sorry`. `make canary` fails unless `lake check` exits with code 1 and the message
# "Axiom 'sorryAx' is not permitted". So it fails, for example, if the sandbox does not start, or if
# Lake changes that message.
# Then `make canary` copies the root lakefile.toml, lake-manifest.json and lean-toolchain into a new
# folder, with the two files of tests/ci-canary-example: `Rpg/Canary.lean` for the `Rpg` library and
# `Main.lean` for the `rpg` game. Each has one `example` proved by `sorry`. `make canary` fails
# unless `lake check` there exits with code 1 and gives the error "declaration uses `sorry`" for
# both files. So it fails, for example, if the root lakefile.toml loses `-E hasSorry` for one of
# the two targets, if a new version of Lean stops `-E hasSorry` from working, or if the sandbox
# does not start.
canary:
	@out=$$(cd tests/ci-canary && lake check 2>&1); status=$$?; \
	echo "$$out" | tail -n 4; \
	if [ $$status -eq 1 ] && echo "$$out" | grep -q "Axiom 'sorryAx' is not permitted"; then \
	  echo "canary: lake check rejected the sorry, as it must"; \
	else \
	  echo "error: lake check must reject tests/ci-canary with exit code 1 and name sorryAx (exit code $$status)"; \
	  exit 1; \
	fi
	@tmp=$$(mktemp -d) || exit 1; \
	trap 'rm -rf -- "$$tmp"' EXIT; trap 'exit 130' HUP INT TERM; \
	cp lakefile.toml lake-manifest.json lean-toolchain "$$tmp/" || exit 1; \
	mkdir "$$tmp/Rpg" || exit 1; \
	cp tests/ci-canary-example/Main.lean "$$tmp/" || exit 1; \
	cp tests/ci-canary-example/Rpg/Canary.lean "$$tmp/Rpg/" || exit 1; \
	out=$$(cd "$$tmp" && lake check 2>&1); status=$$?; \
	if [ $$status -eq 1 ] \
	  && echo "$$out" | grep -E '^error: Rpg/Canary\.lean:[0-9]+:[0-9]+: declaration uses `sorry`' \
	  && echo "$$out" | grep -E '^error: Main\.lean:[0-9]+:[0-9]+: declaration uses `sorry`'; then \
	  echo "canary: the builds of Rpg and rpg rejected the sorry in an example, as they must"; \
	else \
	  echo "$$out"; \
	  echo "error: with the root lakefile.toml, lake check must exit with code 1 and give the error 'declaration uses sorry' for Rpg/Canary.lean and Main.lean (exit code $$status)"; \
	  exit 1; \
	fi

# The fast tests: the combat check, the exit laws against the old solver, the cheating Adventures
# (a demo that prints the errors; the proofs that the spec rejects them are in
# Rpg/Adventures/*/NegativeExamples.lean, which `lake check` checks), the balance check, the
# live-change regressions, the 3D page, two server tests with recorded replies, and the tests of
# the add-mechanic check script. They take about a minute after the build.
tests: build
	$(MAKE) --no-print-directory certify compare-exit-laws cheats validate test-spatial
	lake exe change-check
	python3 tests/live_change_unsatisfiable.py
	python3 tests/live_change_applied.py
	python3 .agents/skills/add-mechanic/scripts/test_check.py

# The make targets that CI runs (.github/workflows/ci.yml), one target after the other. CI runs the
# same targets in four parallel jobs, and a fifth job that passes only if all four pass. The
# workflow also has steps that `make ci` does not have: it builds its own `bwrap`, fails if the
# commit has a `.lake`, and lists the changes to the spec. `make ci` uses the `bwrap` on PATH, or
# the one that COMPARATOR_BWRAP names, and it can reuse the `.lake` of your checkout.
ci: install comparator canary tests agree